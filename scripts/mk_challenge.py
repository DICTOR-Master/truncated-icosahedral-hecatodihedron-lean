#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean sources of this repository (DictoHeptahedra/, DictoNesting/,
Grp7/).

Every definition and every theorem statement is copied from the source file named in the comment before its group,
character for character, except that the long coordinate lists (`![...]`) are re-wrapped onto fewer lines (line breaks
only). The source namespaces DictoHeptahedraProof, DictoNesting, Grp7, Grp7.Rec009, Grp7.Rec009b, Grp7.Rec016,
Grp7.Rec016b, Grp7.Rec016c and Grp7.Rec016v all become TIHecatodihedron (DictoNesting.VolH becomes TIHecatodihedron.VolH).
Challenge.lean proves nothing (each proof is `sorry`); Solution.lean is the same text with each proof applying the
library theorem.
Run from the repository root: python3 scripts/mk_challenge.py
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STOPS = ("/--", "/-!", "lemma ", "theorem ", "def ", "noncomputable ", "abbrev ", "instance ", "set_option ",
         "end ", "namespace ", "open ", "section", "@[", "variable ")
WIDTH = 118


def block(fname, name):
    """The docstring and text of the declaration `name` in fname: up to the next blank line or declaration."""
    lines = (ROOT / fname).read_text(encoding="utf-8").split("\n")
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem|lemma) " + re.escape(name) + r"[ :{(]")
    for i, line in enumerate(lines):
        if pat.match(line):
            start = i
            if lines[i - 1].rstrip().endswith("-/"):
                j = i - 1
                while not lines[j].startswith("/-"):
                    j -= 1
                if lines[j].startswith("/--"):
                    start = j
            end = i + 1
            while end < len(lines) and lines[end].strip() != "" and not lines[end].startswith(STOPS):
                end += 1
            return lines[start:end]
    raise SystemExit(f"{name} not found in {fname}")


def wrap(text):
    """Re-wrap one definition whose body is a long list: join its lines, then break after a comma when a line passes
    WIDTH characters (line breaks only; Lean ignores them inside brackets)."""
    flat = " ".join(part.strip() for part in text)
    out, line = [], ""
    for tok in re.split(r"(?<=,) ", flat):
        cand = tok if not line else line + " " + tok
        if line and len(cand) > WIDTH:
            out.append(line)
            line = "  " + tok
        else:
            line = cand
    out.append(line)
    return out


def data(fname, name):
    """A data definition (docstring kept as is, body re-wrapped)."""
    lines = block(fname, name)
    k = next(i for i, ln in enumerate(lines) if ln.startswith(("def ", "noncomputable def ")))
    return lines[:k] + wrap(lines[k:])


def statement(fname, name):
    """Docstring and statement of theorem `name` (up to `:=`), without its proof."""
    text = "\n".join(block(fname, name))
    m = re.search(r" :=( by|$)", text, flags=re.M)  # the first `:=` that starts the proof (not a `let`)
    if not m:
        raise SystemExit(f"no := in {name}")
    return text[:m.start()]


ZPHI, BASIC, SPHERE = "DictoHeptahedra/ZPhi.lean", "DictoNesting/Basic.lean", "Grp7/Sphere.lean"
ST = {s: f"DictoNesting/Cycle/St_{s}.lean" for s in ["h", "ti", "rti", "jti", "dp"]}
VOLH = "DictoNesting/Vol/H.lean"
R009, R009B, R016 = "Grp7/Rec009.lean", "Grp7/Rec009b.lean", "Grp7/Rec016.lean"
R016B, R016V, R016C = "Grp7/Rec016b.lean", "Grp7/Rec016v.lean", "Grp7/Rec016c.lean"
LIB = {ST["h"]: "DictoNesting", ST["ti"]: "DictoNesting", ST["jti"]: "DictoNesting", R009: "Grp7.Rec009",
       R009B: "Grp7.Rec009b", R016: "Grp7.Rec016", R016B: "Grp7.Rec016b", R016V: "Grp7.Rec016v", R016C: "Grp7.Rec016c"}

# (theorem, source file)
THMS = [("h_two", ST["h"]), ("ti_two", ST["ti"]), ("jti_two", ST["jti"]), ("face_counts", R009)]
THMS += [(n, R016) for n in ["face_shapes", "sR_ne_sP", "sides_unit", "fL_on", "inc_ok", "fL_cyc", "edge_count", "dihedral", "face_dist",
                             "no_insphere"]]
THMS += [(n, R016V) for n in ["volume_paper"]]
THMS += [(n, R016B) for n in ["pk_poles", "pk_polar", "pk_polar_ti", "pk_deg_eq", "pk_degrees", "shield_apices",
                              "apex_count", "h_corners", "h_hull", "pent_ok", "h_planes", "planes_match", "pk5_cut",
                              "pk5_plane"]]
THMS += [(n, R016C) for n in ["corner_radii", "radii_unit", "apex_idx", "apex_dp", "apex_edges", "apex_edge_unit",
                              "rhombus_diags", "rhombus_cos", "face_apices", "pyramids", "hhE_ok", "hhE_inj",
                              "hhE_cover", "shield_height", "euler", "radii_decimals", "shield_construction",
                              "touch_mid"]]
THMS += [(n, R009B) for n in ["midsphere_touch", "midsphere_cuts", "polar_h", "polar_o", "core_real", "hull_real"]]

HEADER = """/-!
# The DICTO Truncated-Icosahedral Hecatodihedron: 102 faces, the Shield apices on the canonical pentakis dodecahedron

**Informal statement.** Exact numbers `a + bφ` (`φ = gold`, the golden ratio) are pairs of integers (`ZP`, `ev`), exact
vectors are triples of them (`ZV`, `evV`); points of space are `Fin 3 → ℝ`, with dot product `rdot` and squared length
`rsq`. `faceSolid a b` is the solid `{x | a i · x ≤ b i for all i}` (`fLin`), `cornerSolid p` the convex hull of the
corners `p j`; `polarIn ρ S = {x | y · x ≤ ρ for every y ∈ S}` is the polar of `S` in the sphere `|x|² = ρ`.

Coordinates are the paper's times 228 (the frame of DICTO's golden cycle). `H`, the DICTO Truncated-Icosahedral
Hecatodihedron, has corners `hP` (80) and face planes `hA`, `hB` (102); `TI`, the truncated icosahedron of edge `1/φ`,
corners `tiP` and planes `tiA`, `tiB`; `jtI`, the joined truncated icosahedron, corners `jtiP` and planes `jtiA`,
`jtiB`; `rtiP` are the corners of the rectified truncated icosahedron. `TI`'s midsphere is `|x|² = r2 = 342²` (the
paper's radius `3/2`); `qc i` is the pole of `H`'s face plane `i` in it, `O = cornerSolid qc` the DICTO
Ogdoecontahedron; `pkP i` is the pole of `TI`'s face plane `i`. `nOn i` counts the corners of `H` on its plane `i`,
`tiOn i` those of `TI` on its plane `i`, `pkDeg i` the planes `tiP j · x = r2` through `pkP i`; `apices` are the poles
`pkP i` with `pkDeg i = 6`; `pent` lists `TI`'s pentagon planes (`pentA`, `pentB`). `VolH.fL i` lists the corners of face
`i` in cyclic order, `side i k`, `diag i k` the squared sides and diagonals (`d2`), `sP`, `sR`, `dP` the squared pentagon
side, rhombus side and pentagon diagonal; `inc j` the faces through corner `j`, `common j k` the faces through both
corners, `edges` the pairs of corners on two common faces, `cosB e v d` the test `cos² = v / d` (acute) for the angle of
the two face normals at edge `e`. `cA`, `cB` list `jtI`'s 90 planes followed by the 12 pentagon planes, and `sigH`
matches `H`'s planes with them; `hexPair h1 h2` lists the corners of `H` on both planes `h1`, `h2` of `TI`.

1. `h_two`, `ti_two`, `jti_two`: `H`, `TI` and `jtI` are both the hull of their corners and the solid of their planes.
2. `face_counts`, `face_shapes`, `sR_ne_sP`, `sides_unit`: `H` has 102 faces, **12 regular pentagons (side `1/φ`), 30
   rhombi and 60 isosceles triangles** (legs `√(33/4 − 7√5/2)` ≈ 0.65097, base `1/φ`); `fL_on`, `fL_cyc`, `inc_ok`: the
   listed corners of each face are exactly the corners of `H` on its plane, consecutive ones lie on two common planes (so
   the list runs round the face's boundary, edge by edge), and `inc j` lists exactly the planes through corner `j`: the
   face shapes, edges and edge angles are read from these lists; `edge_count`: **180 edges**;
   `dihedral`: **only two edge angles**, normal-angle cosines² `(17 + 9φ)/36` on 120 edges (≈ 159.45°) and
   `(43 − φ)/45` on 60 (≈ 163.53°); `volume_paper`: volume `(189√5 − 365)/4` ≈ 14.4042 in the paper's units.
3. `face_dist`: the 90 rhombi and triangles are at distance `3/2` from the centre and the 12 pentagons at
   `√((43 − φ)/20)` ≈ 1.4384; `no_insphere`: **no insphere**: for any centre `x` and radius `r`, a triangle plane and
   its opposite plane (central symmetry) force `r = 3/2`, a pentagon plane and its opposite force `r` ≈ 1.4384;
   `midsphere_touch`: the midsphere touches each rhombus and triangle at the pole `qc i` only, which lies on the face,
   and lies on `H`'s side; `touch_mid`: `qc i` is the midpoint of the face's two corners of `TI`, the centre of each
   rhombus and the midpoint of the base (a boundary edge) of each triangle; `midsphere_cuts`: the pentagon planes cut it.
4. `pk_poles`, `pk_polar`, `pk_polar_ti`: the 32 poles of `TI`'s face planes span the **canonical pentakis
   dodecahedron**, the polar of `TI` in its midsphere (and its polar is `TI`); `pk_deg_eq`, `pk_degrees`: 12 five-fold
   corners (poles of the pentagons) and 20 three-fold corners (poles of the hexagons).
5. `shield_apices`, `apex_count`: **the 20 Shield apices (the corners of `H` that are not corners of `TI`) are exactly
   the 20 three-fold corners of the canonical pentakis dodecahedron**; `h_corners`, `h_hull`: `H`'s corners are `TI`'s
   60 and these 20, and `H` is their convex hull.
6. `pent_ok`, `h_planes`: **`H` is `jtI` cut by `TI`'s 12 pentagon planes** (102 = 90 + 12); `planes_match`: the match
   behind it, each plane of `H` bounding the same half-space as one plane of `jtI` or one pentagon plane, one to one;
   `pk5_cut`, `pk5_plane`: the 12 five-fold corners of the pentakis dodecahedron lie outside `H` (cut off), each strictly
   beyond the pentagon plane whose pole it is.
7. `polar_h`, `polar_o`: the polar of `H` in the midsphere is the DICTO Ogdoecontahedron `O`, and the polar of `O` is
   `H` (self-dual compound); `core_real`, `hull_real`: `H ∩ O` is the rectified truncated icosahedron and the hull of
   both is `jtI`.

8. `corner_radii`, `radii_unit`: `TI`'s 60 corners lie at one distance (≈ 1.5315), the 20 apices at another
   (≈ 1.6057); `apex_idx`, `apex_dp`: the apices (`apexIdx`) are `(9 − 9φ/2)` times the corners `dpP` of the golden
   cycle's regular dodecahedron `D′`; `apex_edges`, `apex_edge_unit`: nearest apices at `3/φ²` (`eA`), 30 pairs, three at
   each apex (`aD`, `aEdges`).
9. `rhombus_diags`, `rhombus_cos`: each rhombus has diagonals² `sP` and `eA`, so by the law of cosines its angles have
   cosines `±(89 − 18φ)/109` (≈ 56.68° and 123.32°).
10. `face_apices`, `pyramids`: a pentagon holds no apex (`isApex`, `apexCount`), a rhombus two opposite apices, a
   triangle one, and each apex is the pole of a hexagon of `TI` holding the face's corners of `TI`: splitting each rhombus
   along its short diagonal gives Conway's k6tI on `TI` (60 + 2·30 triangles and 12 pentagons, 132 faces).
11. `hhE_ok`, `hhE_inj`, `hhE_cover`, `shield_height`: `hhE` lists the 30 rhombi, each read as a hexagon–hexagon edge
   `a b` of `TI` with the apices `u v` across it, and covers every edge shared by two hexagons of `TI`, with the poles of
   those two hexagons as its apices; for each entry the triangles `a b (s u)` and `a b (s v)` (apices moved along their
   axes, `s > 0`) are coplanar (`trip`, the triple product, vanishes) exactly when `s = 1`: the one Shield height.

Not stated here: the in-between stages of the Spheres of Dharma (another paper's construction), the catalogue search
of §5 (a report of sources, not mathematics), and the descriptive remarks of §§1, 4 and 5.

**Sources.** DICTO, *The DICTO Truncated-Icosahedral Hecatodihedron* (paper #28), Zenodo, version 3,
doi:10.5281/zenodo.23483485 (concept doi:10.5281/zenodo.23360857): Abstract, Sections 2, 3 and 4. The solid, its
finding as a stage of the Spheres of Dharma, the Shields, the name and the DICTO Ogdoecontahedron and DICTO
Hecatogdoecontahedron are DICTO's; the truncated icosahedron, the pentakis dodecahedron, the joined truncated
icosahedron (combinatorially the rhombic enneacontahedron; here 30 of its faces are rhombi and 60 are kites), the
rectified truncated icosahedron and Conway's notation are classical, as the
paper states. Every definition and statement is copied from the Lean sources by `scripts/mk_challenge.py` (namespaces
renamed, coordinate lists re-wrapped); the comment before each group names its file. The Lean code was written with
Claude (Anthropic).
-/"""


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import Grp7.Rec016b", "public import Grp7.Rec016v", "public import Grp7.Rec016c"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace TIHecatodihedron", "",
            "open Set MeasureTheory", "open scoped Pointwise", "", "variable {m n : ℕ}", ""]
    if solution:
        # the library's data and the copies here agree by unfolding, which for the edge lists takes long
        out += ["set_option maxHeartbeats 0", ""]
    out += ["-- from ZPhi.lean", ""]
    for nm in ["ZP", "ZV", "zpAdd", "zpSub", "zpMul", "zvAdd", "zvSub", "zvSmul", "zvDot", "zpPos", "gold", "ev", "evV",
               "fLin"]:
        out += block(ZPHI, nm)
    out += ["", "-- from Basic.lean", ""]
    for nm in ["faceSolid", "cornerSolid"]:
        out += block(BASIC, nm)
    out += ["", "-- from Sphere.lean", ""]
    for nm in ["rdot", "rsq", "polarIn"]:
        out += block(SPHERE, nm)
    for s, names in [("h", ["hP", "hA", "hB"]), ("ti", ["tiP", "tiA", "tiB"]), ("rti", ["rtiP"]),
                     ("jti", ["jtiP", "jtiA", "jtiB"]), ("dp", ["dpP"])]:
        out += ["", f"-- from St_{s}.lean", ""]
        for nm in names:
            out += data(ST[s], nm)
    out += ["", "-- from Vol/H.lean", "", "namespace VolH", ""]
    out += data(VOLH, "fL")
    out += ["", "end VolH", ""]
    out += ["-- from Rec009.lean", ""]
    for nm in ["r2", "qc"]:
        out += data(R009, nm)
    out += block(R009, "nOn")
    out += ["", "-- from Rec016.lean", ""]
    for nm in ["d2", "sP", "dP", "sR", "side", "diag"]:
        out += block(R016, nm)
    out += data(R016, "inc")
    for nm in ["common", "edges", "cosB"]:
        out += block(R016, nm)
    out += ["", "-- from Rec016b.lean", ""]
    out += data(R016B, "pkP")
    for nm in ["tiOn", "pkDeg", "apices"]:
        out += block(R016B, nm)
    out += data(R016B, "pent")
    for nm in ["pentA", "pentB", "cA", "cB"]:
        out += block(R016B, nm)
    out += data(R016B, "sigH")
    out += ["", "-- from Rec016c.lean", ""]
    for nm in ["rT2", "rA2", "eA"]:
        out += block(R016C, nm)
    for nm in ["apexIdx", "hhE"]:
        out += data(R016C, nm)
    for nm in ["aD", "aEdges", "isApex", "apexCount", "trip", "hexPair"]:
        out += block(R016C, nm)
    out.append("")
    for nm, fname in THMS:
        out.append(f"-- from {fname.split('/')[-1]}")
        out.append(statement(fname, nm) + " := by")
        out.append(f"  apply {LIB[fname]}.{nm} <;> assumption" if solution else "  sorry")
        out.append("")
    out += ["end TIHecatodihedron", ""]
    return "\n".join(out)


if __name__ == "__main__":
    # Rec016c writes `Rec016.d2` to choose between two equal definitions of the library; here there is one `d2`
    (ROOT / "Challenge.lean").write_text(build(False).replace("Rec016.d2", "d2"), encoding="utf-8")
    (ROOT / "Solution.lean").write_text(build(True).replace("Rec016.d2", "d2"), encoding="utf-8")
