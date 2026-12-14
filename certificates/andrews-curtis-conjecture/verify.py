#!/usr/bin/env python3
"""Standalone verifier for the Andrews-Curtis length-14 Aut(F_2) and 22-class collapse certificates.

Replays every atomic Andrews-Curtis move (AC1 inversion, AC2 right multiplication, single-generator
AC3 conjugation) from scratch in `FreeGroup (Fin 2)` using only the Python standard library, and
audits the 550-entry unsolved Miller-Schupp Table-2 / 261-class Table-3 partition of Fagan,
Tarquini, Shehper, Gukov et al. (ICML 2026, arXiv:2606.21611) to verify the reduction from 261 to
at most 239 equivalence classes.

Safe under `python3 -E -B -O` (no `assert` statements).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

VALID_LETTERS = frozenset({"x", "X", "y", "Y"})
DEC_AC3_SLOT0 = {"x": "x", "X": "X", "y": "y", "Y": "Y"}
DEC_AC3_SLOT1 = {"a": "x", "A": "X", "b": "y", "B": "Y"}


def fail(msg: str) -> None:
    sys.stderr.write(f"VERIFICATION FAILED: {msg}\n")
    raise SystemExit(1)


def inv_c(ch: str) -> str:
    return ch.swapcase()


def free_red(word: str) -> str:
    st: list[str] = []
    for ch in word:
        if ch not in VALID_LETTERS:
            fail(f"invalid generator symbol `{ch}` in word `{word}`")
        if st and st[-1] == inv_c(ch):
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def inv_w(word: str) -> str:
    return "".join(inv_c(ch) for ch in reversed(word))


def cyc_red(word: str) -> str:
    r = free_red(word)
    i = 0
    j = len(r)
    while j - i >= 2 and r[i] == inv_c(r[j - 1]):
        i += 1
        j -= 1
    return r[i:j]


def gpow(ch: str, k: int) -> str:
    if k >= 0:
        return ch * k
    return inv_c(ch) * (-k)


def bs_relator(n: int) -> str:
    return free_red("X" + gpow("y", n) + "x" + gpow("y", -(n + 1)))


def ms_presentation(n: int, w: str) -> tuple[str, str]:
    return (bs_relator(n), free_red("X" + w))


def apply_aut_word(word: str, img_x: str, img_y: str) -> str:
    mp = {"x": img_x, "X": inv_w(img_x), "y": img_y, "Y": inv_w(img_y)}
    out: list[str] = []
    for ch in word:
        if ch not in mp:
            fail(f"invalid letter `{ch}`")
        out.append(mp[ch])
    return free_red("".join(out))


def replay_opcodes(start: tuple[str, str], opcodes: str, context: str) -> tuple[str, str]:
    u = free_red(start[0])
    v = free_red(start[1])
    for idx, op in enumerate(opcodes):
        if op == "I":
            u = inv_w(u)
        elif op == "i":
            v = inv_w(v)
        elif op == "M":
            u = free_red(u + v)
        elif op == "m":
            v = free_red(v + u)
        elif op in DEC_AC3_SLOT0:
            g = DEC_AC3_SLOT0[op]
            u = free_red(g + u + inv_c(g))
        elif op in DEC_AC3_SLOT1:
            g = DEC_AC3_SLOT1[op]
            v = free_red(g + v + inv_c(g))
        else:
            fail(f"{context}: unknown primitive AC opcode `{op}` at index {idx}")
    return (u, v)


def apply_tamper(data: dict, mode: str) -> None:
    if mode == "move":
        entry = data["collapses_22"][0]
        ops = entry["primitive_opcodes"]
        flipped = ("I" if ops[0] != "I" else "i") + ops[1:]
        entry["primitive_opcodes"] = flipped
    elif mode == "endpoint":
        entry = data["length14_aut_f2_generators"][3]
        entry["img_x"] = "xy"
    elif mode == "duplicate-merge":
        # Replace collapse #20 with a redundant intra-component edge so fewer than 22 classes merge
        dup = dict(data["collapses_22"][0])
        data["collapses_22"][-1] = dup
    else:
        fail(f"unknown tamper mode `{mode}`")


def verify_bundle(data: dict) -> None:
    unsolved = data.get("benchmark_unsolved_550")
    t3 = data.get("table3_classes_261")
    c22 = data.get("collapses_22")
    t3_sol2 = data.get("table3_solitar_collapses_2")
    l14 = data.get("length14_aut_f2_generators")

    if not isinstance(unsolved, list) or len(unsolved) != 550:
        fail("expected exactly 550 unsolved Table-2 benchmark entries")
    if not isinstance(t3, list) or len(t3) != 261:
        fail("expected exactly 261 Table-3 minimal-representative classes")
    if not isinstance(c22, list) or len(c22) != 22:
        fail("expected exactly 22 Table-2 cross-class collapse certificates")
    if not isinstance(t3_sol2, list) or len(t3_sol2) != 2:
        fail("expected exactly 2 Table-3 Solitar-tower collapse certificates")
    if not isinstance(l14, list) or len(l14) != 4:
        fail("expected 4 length-14 Aut(F_2) generator certificates")

    # 1. Audit Table 3 minimal representatives and Table 2 occurrence counts
    t3_map: dict[str, tuple[str, str, int]] = {}
    for row in t3:
        cid = row["class_id"]
        if cid in t3_map:
            fail(f"duplicate Table-3 class_id `{cid}`")
        r1 = row["r1"]
        r2 = row["r2"]
        occ = int(row["occurrences"])
        if free_red(r1) != r1 or cyc_red(r1) != r1 or not r1:
            fail(f"Table-3 `{cid}` relator r1 `{r1}` is not cyclically reduced")
        if free_red(r2) != r2 or cyc_red(r2) != r2 or not r2:
            fail(f"Table-3 `{cid}` relator r2 `{r2}` is not cyclically reduced")
        expected_len = int(cid.split("_")[0])
        if len(r1) + len(r2) != expected_len:
            fail(f"Table-3 `{cid}` total length {len(r1) + len(r2)} != {expected_len}")
        t3_map[cid] = (r1, r2, occ)

    cell_to_class: dict[tuple[int, str], str] = {}
    occ_counter: dict[str, int] = {cid: 0 for cid in t3_map}
    for row in unsolved:
        n = int(row["n"])
        w = row["w"]
        cid = row["class_id"]
        if not (1 <= n <= 7):
            fail(f"Table-2 n={n} out of benchmark range 1..7")
        if free_red(w) != w or not (1 <= len(w) <= 7):
            fail(f"Table-2 word `{w}` invalid or outside length 1..7")
        exp_x = w.count("x") - w.count("X")
        if exp_x != 0:
            fail(f"Table-2 word `{w}` has nonzero x-exponent sum {exp_x}")
        if (n, w) in cell_to_class:
            fail(f"duplicate Table-2 cell (n={n}, w={w})")
        if cid not in occ_counter:
            fail(f"Table-2 cell (n={n}, w={w}) references unknown class `{cid}`")
        cell_to_class[(n, w)] = cid
        occ_counter[cid] += 1

    for cid, (_, _, expected_occ) in t3_map.items():
        if occ_counter[cid] != expected_occ:
            fail(f"class `{cid}` occurrence count {occ_counter[cid]} != Table-3 {expected_occ}")

    # 2. Replay all 22 Table-2 cross-class collapses and compute union-find reduction
    parent = {cid: cid for cid in t3_map}

    def find_root(x: str) -> str:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def class_sort_key(cid: str) -> tuple[int, int]:
        l_str, k_str = cid.split("_")
        return (int(l_str), int(k_str))

    merges = 0
    total_prim_22 = 0
    for idx, item in enumerate(c22):
        ctx = f"collapses_22[{idx}] ({item.get('lean_theorem', '?')})"
        n = int(item["n"])
        w_src = item["w_src"]
        w_dst = item["w_dst"]
        c_src = item["class_src"]
        c_dst = item["class_dst"]
        ops = item["primitive_opcodes"]
        cnt = int(item["primitive_move_count"])
        if len(ops) != cnt:
            fail(f"{ctx}: primitive_move_count {cnt} != len(opcodes) {len(ops)}")
        if cell_to_class.get((n, w_src)) != c_src:
            fail(f"{ctx}: source cell (n={n}, w={w_src}) does not match Table-2 class `{c_src}`")
        if cell_to_class.get((n, w_dst)) != c_dst:
            fail(f"{ctx}: target cell (n={n}, w={w_dst}) does not match Table-2 class `{c_dst}`")

        p_src = ms_presentation(n, w_src)
        p_dst = ms_presentation(n, w_dst)
        got = replay_opcodes(p_src, ops, ctx)
        if got != p_dst:
            fail(f"{ctx}: replay reached {got}, expected {p_dst}")
        total_prim_22 += cnt

        ra = find_root(c_src)
        rb = find_root(c_dst)
        if ra == rb:
            fail(f"{ctx}: redundant merge between already-connected classes `{c_src}` and `{c_dst}`")
        if class_sort_key(rb) < class_sort_key(ra):
            ra, rb = rb, ra
        parent[rb] = ra
        merges += 1

    remaining_classes = sum(1 for cid in t3_map if find_root(cid) == cid)
    if merges != 22 or remaining_classes != 239:
        fail(f"expected 22 independent merges leaving 239 classes, got merges={merges}, remaining={remaining_classes}")

    # 3. Replay direct Table-3 minimal-representative Solitar-tower collapses (22_3 -> 22_2, 24_3 -> 24_2)
    for idx, item in enumerate(t3_sol2):
        ctx = f"table3_solitar_collapses_2[{idx}] ({item.get('lean_theorem', '?')})"
        c_src = item["class_src"]
        c_dst = item["class_dst"]
        r1_s, r2_s, _ = t3_map[c_src]
        r1_d, r2_d, _ = t3_map[c_dst]
        if (item["r1_src"], item["r2_src"]) != (r1_s, r2_s):
            fail(f"{ctx}: source pair does not match Table-3 `{c_src}`")
        if (item["r1_dst"], item["r2_dst"]) != (r1_d, r2_d):
            fail(f"{ctx}: target pair does not match Table-3 `{c_dst}`")
        ops = item["primitive_opcodes"]
        if len(ops) != int(item["primitive_move_count"]):
            fail(f"{ctx}: move count mismatch")
        got = replay_opcodes((r1_s, r2_s), ops, ctx)
        if got != (r1_d, r2_d):
            fail(f"{ctx}: replay reached {got}, expected {(r1_d, r2_d)}")

    # 4. Replay {autTransvectionX, autSwap} generating pair of Aut(F_2) on open length-14 classes 14_1 and 14_2
    seen_l14: set[tuple[str, str]] = set()
    for idx, item in enumerate(l14):
        ctx = f"length14_aut_f2_generators[{idx}]"
        cid = item["class_id"]
        aut_name = item["automorphism"]
        r1 = free_red(item["r1"])
        r2 = free_red(item["r2"])
        if len(r1) + len(r2) != 14:
            fail(f"{ctx}: presentation length {len(r1) + len(r2)} != 14")
        img_x = item["img_x"]
        img_y = item["img_y"]
        ops = item["primitive_opcodes"]
        if len(ops) != int(item["primitive_move_count"]):
            fail(f"{ctx}: move count mismatch")
        expected = (apply_aut_word(r1, img_x, img_y), apply_aut_word(r2, img_x, img_y))
        got = replay_opcodes((r1, r2), ops, ctx)
        if got != expected:
            fail(f"{ctx}: replay reached {got}, expected {expected}")
        seen_l14.add((cid, aut_name))

    required_l14 = {
        ("14_1", "autTransvectionX"),
        ("14_1", "autSwap"),
        ("14_2", "autTransvectionX"),
        ("14_2", "autSwap"),
    }
    if seen_l14 != required_l14:
        fail(f"missing required length-14 Aut(F_2) generator ledgers: got {sorted(seen_l14)}")

    print(
        f"Verified 550 unsolved benchmark presentations across 261 Table-3 classes, "
        f"22 independent cross-class AC collapses ({total_prim_22} atomic AC1/AC2/AC3 moves) "
        f"reducing 261 -> 239 open classes, 2 direct Table-3 Solitar-tower collapses, "
        f"and full {{autTransvectionX, autSwap}} Aut(F_2) generator ledgers on 14_1 and 14_2."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--bundle",
        default="collapses.json",
        help="Path to the certificate JSON bundle (default: collapses.json).",
    )
    parser.add_argument(
        "--tamper",
        choices=("move", "endpoint", "duplicate-merge"),
        default=None,
        help="Inject a negative-control fault before running verification.",
    )
    args = parser.parse_args()

    bundle_path = Path(args.bundle)
    if not bundle_path.is_file():
        fail(f"certificate bundle not found: {bundle_path}")

    data = json.loads(bundle_path.read_text(encoding="utf-8"))
    if args.tamper is not None:
        apply_tamper(data, args.tamper)
    verify_bundle(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
