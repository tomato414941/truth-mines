"""Bind the integer stream consumed by the exact checker to Witness49BgCert.lean."""
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "TruthMines" / "UnconditionalPrimeGaps"
# Pin both ends of the numerical interface including the exact proposition,
# all five comparisons, both normalized profiles, the packet and all densities.
# These are the ten project modules in the transitive declaration dependencies
# of Witness49Certificate, canonicalProbedThreeArrayEnergy, F49, U49 and pkt49.
REDUCTION_HASHES = {
    "ChebyshevTubeAlgebra.lean": "055a454fb936dce28501a5813a9f0db3102c470ee57537972ffd48bdcc99e1d7",
    "ProbedOrdinarySieveCore.lean": "f3c92e7e583482f5bdd84801c78f271dac4cfdaa9439f4fce296ab88d60c97e2",
    "UnconditionalPrimeGap240.lean": "7c12008ac4ecf5e0ee55a261bcd1795b6cda0f23b4f868a8bbc1fa71a183301b",
    "Witness49BgCert.lean": "2273ab0f10e4db3dd60180df8ea233dbc3641d10101cd4efe8b110bf89c841ce",
    "Denom49TreeDecomp.lean": "8d481c7458e0b0b46a923266022990165e37f9e413ade5fa6cb158018be767f2",
    "ProbedOrdinarySieveKernels.lean": "bcee5b33ba164d5f6c50610c317429f10ace4531e0bc5166167e42fc96e2fdb7",
    "ProbedEulerAsymptotics.lean": "8a384aaef750ef73272041c9490f7021c38483acd8608a30d6ea5ecc811b0b7a",
    "ActiveBackgroundTree.lean": "0f10a040cdf9ad6bb0a27b37e97bc1458a0ba4a436e56fa80ad8db2b6792df3a",
    "BackgroundSimplexPeel.lean": "03c07a3b7ec5fd9e0093ac0eb8c50e40580cf65620eb7ab983a3b86e6865bfb3",
    "TwoArrayPrimeSieve.lean": "16feb42e9e12101a03edeaad2db7a76c16db9be994d4a8b6b7c91d2e371c776b",
}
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
    "schema": "unconditional-prime-gaps-witness49-v2",
    "lean_module": "TruthMines.UnconditionalPrimeGaps.UnconditionalPrimeGap240",
    "lean_proposition": "TruthMines.UnconditionalPrimeGaps.Witness49Certificate",
    "K": 49, "T_extra": 4, "scale_witness": 54,
    "alpha": [132, 125], "beta": [118, 125], "CV": [96, 125],
    "cL": [96, 125], "cH": [48, 125],
    "probe_exponents_min": 9, "probe_exponents_max": 17,
    "v0_bounds": [[104441498, 100000000], [104441537, 100000000]],
    "active_target_lo": [-104441498, 100000000],
    "active_target_hi": [-5547632, 100000000],
    "J_min": [39576576, 10000000],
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
    options = {"--tamper", "--tamper-numerator", "--tamper-profile"}
    if len(sys.argv) not in (2, 3) or (len(sys.argv) == 3 and sys.argv[2] not in options):
        raise ValueError("usage: bind.py OUTPUT [--tamper|--tamper-numerator|--tamper-profile]")
    mode = sys.argv[2] if len(sys.argv) == 3 else ""
    data = json.loads((HERE / "witness49.json").read_bytes())
    if mode == "--tamper":
        data["cnHZ49"][4] += 1
    if mode == "--tamper-numerator":
        data["J_min"][0] -= 1
    for name, digest in REDUCTION_HASHES.items():
        source = (LEAN / name).read_bytes()
        if name == "ChebyshevTubeAlgebra.lean" and mode == "--tamper-profile":
            # Remove the normalization of the tagged sum in symChebProfile.
            # Keep the original coefficient file and every other source unchanged.
            normal = "((n : ℝ)⁻¹) * ∑ a : Fin T_extra,".encode()
            if source.count(normal) != 1:
                raise ValueError("normalization mutation site missing")
            source = source.replace(normal, "∑ a : Fin T_extra,".encode())
        if hashlib.sha256(source).hexdigest() != digest:
            raise ValueError("Lean reduction changed in " + name)
    text = (LEAN / "Witness49BgCert.lean").read_text()
    root = " ".join((LEAN / "UnconditionalPrimeGap240.lean").read_text().split())
    # Demand the literal bounds in their respective fields, even after a
    # deliberate refresh of the source digests.
    param = {k: v for k, v in data.items() if k not in KEYS}
    if json.dumps(param, sort_keys=True) != json.dumps(PARAMETERS, sort_keys=True):
        raise ValueError("witness parameters changed")
    lo, hi = data["v0_bounds"]
    left, right = data["active_target_lo"], data["active_target_hi"]
    num, den = data["J_min"]
    statements = (
        f"def Denom49ActiveTreeCert : Prop := -({-left[0]} : ℝ) / {left[1]} < vActive49 ∧ "
        f"vActive49 < -({-right[0]} : ℝ) / {right[1]}",
        f"background : ({lo[0]} : ℝ) / {lo[1]} ≤ v0_49 ∧ v0_49 ≤ ({hi[0]} : ℝ) / {hi[1]}",
        f"numerator : ({num} : ℝ) / {den} ≤ (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49",
    )
    if any(root.count(s) != 1 for s in statements):
        raise ValueError("certificate boundaries do not match the Lean proposition")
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
    Path(sys.argv[1]).write_text("\n".join(rows) + "\n")
    print("PASS witness matched to Lean")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        print(error, file=sys.stderr)
        sys.exit(3)
