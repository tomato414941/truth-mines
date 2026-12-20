"""Bind the integer stream consumed by the exact checker to Witness49BgCert.lean."""
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "TruthMines" / "UnconditionalPrimeGaps" / "Witness49BgCert.lean"
WITNESS_HASH = "7e3a238bc170734a93b2cb83f94c88fbb80e69893d5148ebd78cf0f325e95843"
KEYS = {
    "cStarZ49": (),
    "cg49": (29,),
    "cphis49": (4, 13),
    "cHF0_49": (9,),
    "cHF_49": (4, 9),
    "cHU0_49": (9,),
    "cHU_49": (4, 9),
    "cnLZ49": (9,),
    "cnHZ49": (9,),
}
PARAMETERS = {
    "schema": "unconditional-prime-gaps-witness49-v1",
    "lean_module": "TruthMines.UnconditionalPrimeGaps.UnconditionalPrimeGap240",
    "lean_proposition": "TruthMines.UnconditionalPrimeGaps.Denom49ActiveTreeCert",
    "K": 49, "T_extra": 4, "scale_witness": 54, "scale_bg_tube": 88,
    "alpha": [132, 125], "beta": [118, 125], "CV": [96, 125],
    "cL": [96, 125], "cH": [48, 125],
    "probe_exponents_min": 9, "probe_exponents_max": 17,
    "v0_bounds": [[104441498, 100000000], [104441574, 100000000]],
    "active_target_lo": [-104441498, 100000000],
    "active_target_hi": [-5500199, 100000000],
}


def flatten(value, shape):
    if shape:
        if type(value) is not list or len(value) != shape[0]:
            raise ValueError("wrong witness dimensions")
        return [x for row in value for x in flatten(row, shape[1:])]
    if type(value) is not int:
        raise ValueError("nonintegral witness")
    return [value]


def main():
    if len(sys.argv) not in (2, 3) or (len(sys.argv) == 3 and sys.argv[2] != "--tamper"):
        raise ValueError("usage: bind.py OUTPUT [--tamper]")
    data = json.loads((HERE / "witness49.json").read_bytes())
    if len(sys.argv) == 3:
        data["cnHZ49"][4] += 1
    src = LEAN.read_bytes()
    if hashlib.sha256(src).hexdigest() != WITNESS_HASH:
        raise ValueError("Lean witness definitions changed")
    text = src.decode()
    rows = []
    for key, shape in KEYS.items():
        values = flatten(data.pop(key), shape)
        decl = text.split("def " + key + " ", 1)[1].split("\n\n", 1)[0]
        if shape:
            literal = [int(n) for block in re.findall(r"\[([^\]]*)\]", decl)
                       for n in re.findall(r"-?[0-9]+", block)]
        else:
            literal = [int(decl.split(":=")[1])]
        if values != literal:
            raise ValueError("witness mismatch in " + key)
        rows.append(" ".join(map(str, values)))
    if json.dumps(data, sort_keys=True) != json.dumps(PARAMETERS, sort_keys=True):
        raise ValueError("witness parameters changed")
    Path(sys.argv[1]).write_text("\n".join(rows) + "\n")
    print("PASS witness matched to Lean")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        print(error, file=sys.stderr)
        sys.exit(3)
