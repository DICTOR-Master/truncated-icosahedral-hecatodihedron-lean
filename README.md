# The DICTO Truncated-Icosahedral Hecatodihedron: 102 faces, the Shield apices on the canonical pentakis dodecahedron (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of the exact results of **DICTO's paper *The DICTO Truncated-Icosahedral
Hecatodihedron*** (paper #28, Zenodo, version 3, DICTO DOI: 10.5281/zenodo.23483485; concept DOI
10.5281/zenodo.23360857): the DICTO Truncated-Icosahedral Hecatodihedron `H` is a convex solid of 102 faces (12 regular
pentagons, 30 rhombi, 60 isosceles triangles), 80 corners and 180 edges, with only two edge angles and volume
`(189√5 − 365)/4`; its 90 rhombi and triangles touch the truncated icosahedron's midsphere (each at a point of the face:
the centre of each rhombus, the midpoint of the base of each triangle) and its pentagons lie closer, so it has no
insphere (a point at one distance `r` from a face plane and from its opposite plane must have `r` equal to that plane's
distance from the centre; a pair of opposite triangle planes forces `r = 3/2`, a pair of opposite pentagon planes
`r` ≈ 1.4384); **the 20 Shield apices are exactly the 20 three-fold vertices of the canonical pentakis
dodecahedron** (the truncated icosahedron's polar in its own midsphere), so `H` is the convex hull of the truncated
icosahedron and these 20 points; **`H` is the joined truncated icosahedron `jtI` with its 12 five-fold corners cut off
at the truncated icosahedron's pentagon planes**; and with its polar, the DICTO Ogdoecontahedron, it forms a self-dual
compound whose core is the rectified truncated icosahedron and whose hull is `jtI`.

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic), as declared in formalization.yaml.

## The theorems

Exact numbers `a + bφ` (φ the golden ratio, `gold`) are pairs of integers (`ZP`, evaluated by `ev`), exact vectors are
triples of them (`ZV`, `evV`). Points of space are `Fin 3 → ℝ`, with dot product `rdot` and squared length `rsq`. A
solid is `faceSolid a b = {x | a i · x ≤ b i for all i}` (the solution set of its exact face inequalities) or
`cornerSolid p`, the convex hull of its exact corners; `polarIn ρ S = {x | y · x ≤ ρ for all y ∈ S}` is the polar of `S`
in the sphere `|x|² = ρ` about the centre.

The coordinates are those of DICTO's golden cycle: the paper's coordinates times 228. `H` has corners `hP` and face
planes `hA`, `hB`; `TI`, the truncated icosahedron of edge `1/φ` (the Spheres of Dharma), corners `tiP` and planes
`tiA`, `tiB`; `jtI` corners `jtiP` and planes `jtiA`, `jtiB`; `rtiP` are the corners of the rectified truncated
icosahedron. The midsphere is `|x|² = r2 = 342²` (the paper's radius `3/2`); `qc i` is the pole of `H`'s face plane `i`
and `O = cornerSolid qc`; `pkP i` is the pole of `TI`'s face plane `i`. `nOn i`, `tiOn i` count the corners on a face
plane of `H`, `TI`; `VolH.fL i` lists the corners of face `i` in cyclic order, `inc j` the faces through corner `j`,
`common j k` the faces through both; `cA`, `cB` list `jtI`'s 90 planes and then the 12 pentagon planes, `sigH` matches
`H`'s planes with them; `hexPair h1 h2` lists the corners of `H` on two planes of `TI`; `pkDeg i` counts the planes `tiP j · x = r2` through `pkP i`; `apices` are the poles with
`pkDeg i = 6`; `pentA`, `pentB` are `TI`'s 12 pentagon planes (`pent`). The compared theorems (namespace
`TIHecatodihedron`):

| Lean | statement |
|---|---|
| `h_two`, `ti_two`, `jti_two` | `H`, `TI`, `jtI` are both the solid of their face planes and the hull of their corners |
| `face_counts` | of `H`'s 102 face planes, 60 hold three corners, 30 four and 12 five |
| `face_shapes`, `sR_ne_sP` | on its listed corners (in cyclic order) each face is a regular pentagon (equal sides `sP` and diagonals `dP`), a rhombus (sides `sR`) or an isosceles triangle (legs `sR`, base `sP`, `sR ≠ sP`) |
| `fL_on`, `fL_cyc`, `inc_ok` | the listed corners of each face (`VolH.fL i`) are exactly the corners of `H` on its plane; any two consecutive corners of the list (cyclically) lie on two common face planes, so the list runs round the face's boundary edge by edge; `inc j` lists exactly the planes through corner `j`. `face_shapes`, `edge_count` and `dihedral` read these lists |
| `sides_unit` | in the paper's units `sP = 2 − φ = 1/φ²` and `sR = 33/4 − 7√5/2` (legs ≈ 0.65097) |
| `edge_count` | 180 edges (pairs of corners on two common face planes, each on exactly two) |
| `dihedral` | at every edge the face normals make an acute angle with cos² `(17 + 9φ)/36` (120 edges, dihedral ≈ 159.45°) or `(43 − φ)/45` (60 edges, ≈ 163.53°) |
| `volume_paper` | the volume of `H` in the paper's units is `(189√5 − 365)/4` ≈ 14.4042 |
| `face_dist` | the 90 faces with three or four corners are at distance `3/2`, the 12 pentagons at `√((43 − φ)/20)` ≈ 1.4384 |
| `no_insphere` | no point is at one distance from all 102 face planes: for any centre `x` and radius `r`, a face plane and its opposite plane (central symmetry, `opp_ok`) give `r` = the plane's distance from the centre of `H`, so the opposite triangle planes 0, 32 force `r = 3/2` and the opposite pentagon planes 60, 101 force `r` ≈ 1.4384 |
| `midsphere_touch` | each of the 90 faces with three or four corners: the pole `qc i` lies on `H`, on the plane and on the midsphere; every other point of the plane is outside the midsphere; the ball lies on `H`'s side |
| `touch_mid` | for each triangle and each rhombus, the touch point `qc i` is the midpoint of the face's two corners of `TI`: the midpoint of the base (a boundary edge) of each of the 60 triangles, the centre of each rhombus |
| `midsphere_cuts` | each pentagon plane has points of the open ball beyond it |
| `pk_poles` | `pkP i` is the pole `r2 a / b` of `TI`'s face plane `a · x ≤ b` |
| `pk_polar`, `pk_polar_ti` | the polar of `TI` in its midsphere is the hull of the 32 poles (the canonical pentakis dodecahedron), and its polar is `TI` |
| `pk_deg_eq`, `pk_degrees` | the pole of a pentagon lies on 5 face planes of the pentakis dodecahedron, the pole of a hexagon on 6: 12 five-fold and 20 three-fold corners |
| `shield_apices` | the corners of `H` that are not corners of `TI` are exactly the three-fold corners of the canonical pentakis dodecahedron |
| `apex_count` | there are 20 of them |
| `h_corners`, `h_hull` | `H`'s corners are `TI`'s 60 and the 20 apices; `H` is their convex hull |
| `shield_construction` | `H` is `TI` with a Shield pyramid raised on each hexagon: on each of the 20 hexagon planes its pole is a corner of `H` beyond the plane, every apex is such a pole, and `H` is the hull of `TI` and the 20 apices |
| `pent_ok` | the listed planes are exactly `TI`'s five-cornered face planes |
| `h_planes` | `H = jtI ∩` (the 12 pentagon half-spaces) |
| `planes_match` | the match behind `h_planes`: plane `k` of `H` bounds the same half-space as plane `sigH k` of `jtI`'s 90 planes followed by the 12 pentagon planes, and `sigH` is one to one and onto |
| `pk5_cut`, `pk5_plane` | each five-fold corner of the pentakis dodecahedron lies outside `H`: it is the pole of the pentagon plane `pent k`, and lies strictly beyond that plane |
| `polar_h`, `polar_o` | the polar of `H` in the midsphere is `O`, and the polar of `O` is `H` |
| `core_real`, `hull_real` | `H ∩ O` is the rectified truncated icosahedron; the convex hull of `H ∪ O` is `jtI` |
| `corner_radii`, `radii_unit` | `TI`'s 60 corners at squared distance `11/4 − φ/4` (≈ 1.5315²), the 20 apices at `27/2 − 27φ/4` (≈ 1.6057²) |
| `radii_decimals` | the two distances round to the paper's 1.5315 and 1.6057 (bounds `± 0.00005`) |
| `apex_idx`, `apex_dp` | the apices (`apexIdx`) are `(9 − 9φ/2)` times the corners `dpP` of the golden cycle's regular dodecahedron `D′` |
| `apex_edges`, `apex_edge_unit` | nearest apices are `3/φ²` apart (≈ 1.14590): 30 pairs, three at each apex, all other pairs farther |
| `rhombus_diags`, `rhombus_cos` | each rhombus has diagonals² `sP` and `eA`; by the law of cosines its angles have cosines `±(89 − 18φ)/109` (≈ 56.68°, 123.32°) |
| `face_apices`, `pyramids` | no apex on a pentagon, two opposite apices on a rhombus, one on a triangle; each apex is the pole of a hexagon of `TI` holding the face's other corners: split along the short diagonals, the faces are those of Conway's k6tI (60 + 60 triangles, 12 pentagons) |
| `euler` | Euler's formula: the 80 distinct corners, 180 edges and 102 distinct face planes give `V − E + F = 2` |
| `hhE_ok`, `hhE_inj`, `hhE_cover`, `shield_height` | `hhE` lists the 30 rhombi, each read as a hexagon–hexagon edge `a b` of `TI` with the apices `u v` across it; it covers every edge shared by two hexagon planes of `TI` (any two corners of `H` on both), with the poles of those two hexagons as the apices, and exactly 30 pairs of hexagon planes share two corners; for each entry the triangles `a b (s u)` and `a b (s v)` (apices moved along their axes, `s > 0`) are coplanar exactly when `s = 1`: the one Shield height |

## Correspondence with the paper

| Paper #28 | Lean (`Challenge.lean`, namespace `TIHecatodihedron`) |
|---|---|
| Abstract, §2: 102 faces (12 regular pentagons, 30 rhombi, 60 isosceles triangles), 80 corners | `h_two`, `face_counts`, `face_shapes`, `fL_on`, `fL_cyc`, `sR_ne_sP`, `sides_unit` |
| Abstract, §2: 180 edges, only two edge angles | `edge_count`, `dihedral`, `inc_ok` |
| §2 table: volume 14.4042 | `volume_paper` |
| Abstract, §§2–3: 90 faces touch the midsphere at 1.5, the pentagons at 1.4384, no insphere | `face_dist`, `no_insphere`, `midsphere_touch`, `touch_mid`, `midsphere_cuts` |
| §3: the canonical pentakis dodecahedron, the truncated icosahedron's polar in its midsphere | `pk_poles`, `pk_polar`, `pk_polar_ti`, `pk_deg_eq`, `pk_degrees` |
| Abstract, §3: "The 20 Shield apices are the pentakis dodecahedron's 20 three-fold vertices"; the hull of `TI` and these points | `shield_apices`, `apex_count`, `h_corners`, `h_hull` |
| §2: `H` is `TI` with a Shield pyramid raised on each hexagon | `shield_construction` |
| Abstract, §3: the face planes are `jtI`'s 90 and `TI`'s 12 pentagon planes; `jtI` with its five-fold corners cut off | `h_planes`, `planes_match`, `pent_ok`, `jti_two`, `ti_two`, `pk5_cut`, `pk5_plane` |
| Abstract, §4: with the DICTO Ogdoecontahedron a self-dual compound, core `rTI`, hull `jtI` | `polar_h`, `polar_o`, `core_real`, `hull_real` |
| §2: the Shields raised together; one height at which neighbouring triangles lie in one plane | `shield_height`, `hhE_ok`, `hhE_inj`, `hhE_cover` |
| §2: 80 corners, 180 edges, 102 faces (Euler's formula) | `euler` |
| §2: the 20 apices form a regular dodecahedron of edge `3/φ²` | `apex_dp`, `apex_edges`, `apex_edge_unit` |
| §2 table: rhombus angles 56.68° and 123.32°; corners at 1.5315 and 1.6057 | `rhombus_diags`, `rhombus_cos`, `corner_radii`, `radii_unit`, `radii_decimals` |
| Abstract, §5: combinatorially k6tI with 30 pairs of coplanar triangles merged; not Archimedean, Catalan or Johnson | `face_apices`, `pyramids`; `sR_ne_sP` (faces not all regular, so neither Archimedean nor Johnson) and `face_shapes` (three face kinds, so not face-transitive, not Catalan) |

Not formalised, with the reason: the stages of the Spheres of Dharma (§1) are another paper's construction (only its
truncated icosahedron `TI` enters here); the catalogue search of §5 is a report of sources, not a mathematical statement;
"combinatorially k6tI" is proved through the face incidences (`face_apices`, `pyramids`), since Mathlib has no
combinatorial polyhedra or Conway operators to state an isomorphism; §4's details of the compound (the Ogdoecontahedron's 90 sphere corners are the truncated icosahedron's edge midpoints; which corners lie outside the other solid) are proved in DICTO's Lean entry for paper #34a, The DICTO Hecatogdoecontahedron (PALOMAR-2026-12-22-000189), not here; 'the Ogdoecontahedron is the pentakis dodecahedron with its 20 three-fold corners cut off at the hexagon planes' (§4) and 'jtI is the hull of the truncated icosahedron and the whole pentakis dodecahedron' (§3) are not formalised (jtI is fixed exact data). Face shapes are checked on the listed corners of each face, which `fL_on` shows are all the corners on its plane and
`fL_cyc` shows are in boundary order, and angles through exact cosines (law of cosines) rather than through a Mathlib
angle. These limits are stated in
`formalization.yaml` (`status`, `fidelity`) and in `CLAIMS.md`.

## Proof account

Each solid of DICTO's golden cycle is given by exact corners and face planes in ℤ[φ] (scaled to integers), and is proved
to be both the solid of its planes and the hull of its corners from kernel-checked certificates (`DictoNesting/Hull.lean`,
`DictoNesting/HullFan.lean`, `DictoNesting/Cycle/St_*.lean`): every corner satisfies every plane, and a face-fan cover
(each face's corners in cyclic order, the face across each edge with the exact edge multiple, positive fan triangles,
and a pair of opposite corners) puts every point of the planes' solid in the hull. `Grp7/Rec016.lean` reads the faces, sides, edges, edge angles and face distances of `H`
from its exact data by `decide +kernel` (the face lists and incidences it reads are tied to the planes by `fL_on`,
`fL_cyc` and `inc_ok`); `no_insphere` adds, for a supposed centre `x` and radius `r`, the equations of the opposite
planes 0 and 32 (and 60 and 101), which give `r = hB/|hA|` for each pair, `3/2` and ≈ 1.4384, a contradiction; `DictoNesting/Vol/H.lean` computes the volume of `H` exactly by a fan of
tetrahedra (the Dehn library `DehnCanon/`, also the basis of DICTO's entry dehn-canon-lean, PALOMAR-2026-11-20-000003), and `Grp7/Rec016v.lean` restates it for `H` as a subset of `Fin 3 → ℝ`, scaled to the
paper's units. `Grp7/Sphere.lean` holds the general lemmas: the polar of a hull of corners is the solid of the corners'
planes; two plane lists cut the same solid when their planes match one to one up to positive factors; a plane with
`b² = ρ |a|²` touches the sphere `|x|² = ρ` at its pole only. `Grp7/Rec009b.lean` applies them to `H` and `O`.

**How the three solids of the compound are identified** (`Grp7/Rec009.lean`, `Grp7/Rec009b.lean`; all checks exact, by
`decide +kernel`):
- *The polar of `H` is `O`* (`polar_h`). By `polarIn_cornerSolid`, the polar of the hull of `H`'s 80 corners is the solid
  of the 80 planes `hP k · x ≤ r2`. `polO_eq` shows that this solid is the hull of the 102 polar corners `qc` (the point
  `r2 a / b` for each face plane `a · x ≤ b` of `H`). Every `qc i` satisfies all 80 planes (`cornerSolid_subset_faceSolid`).
  Conversely, the certificate `o_i`, `o_k` shows that each of the 80 face planes of the Ogdoecontahedron scaled by
  `6 − 3φ` is a positive multiple of one of the planes `hP k · x ≤ r2` (`inter_subset_of_cover`). So the polar lies in
  that scaled Ogdoecontahedron, which is the hull of its corners (`o_two`), and these corners are all among `qc` (`qc_eq_o`).
  `polar_o` is the reverse: the polar of `O` is the solid of the 102 planes `qc i · x ≤ r2`, and these match `H`'s 102 face
  planes one to one up to positive factors (`faceSolid_eq_of_match`), so it is `H` (`h_two`).
- *The core `H ∩ O` is `rTI`* (`core_eq`, `core_real`). Every corner of `rTI` satisfies the face planes of `H` and the
  planes of `O`, so `rTI ⊆ H ∩ O`. Conversely, the certificate `cs`, `ci1`, `ci2`, `ck` shows that each of `rTI`'s 92 face
  planes is a positive multiple of a face plane of `H` or a plane of `O` (`inter_subset_of_cover`). So `H ∩ O` lies in the
  solid of `rTI`'s planes, which is `rTI` (`rti_two`).
- *The hull of `H ∪ O` is `jtI`* (`hull_eq`, `hull_real`). `cornerSolid_eq_of` takes two checks: the 182 corners of `H` and `O`
  together satisfy all 90 face planes of `jtI`, and every one of `jtI`'s 92 corners is among them. With `jti_two`
  (`jtI` is the solid of its planes), the hull of the combined corners is `jtI`. `hull_real` identifies the hull of
  `H ∪ O` with the hull of the combined corners.
`Grp7/Rec016b.lean` proves the pentakis dodecahedron results: the 32 poles satisfy `b · p = r2 · a` exactly; their hull
is the solid of the 60 planes `tiP j · x ≤ r2` (`pk_two`), which is the polar of `TI`: every pole satisfies every plane,
which puts the hull in the solid, and the reverse inclusion is the face-fan argument of `DictoNesting/HullFan.lean`
applied to the certificate `pk_cover` (each face's poles in cyclic order, the exact edge identity with the face across
each edge, positive fan determinants, and the opposite poles 0 and 16, whose midpoint is the centre); the corners of `H` are matched with `TI`'s corners and the
three-fold poles exactly, giving `shield_apices` and the hull; `Grp7/Rec016c.lean` adds the radii, the apices' dodecahedron, the rhombus angles, the k6tI incidences and the Shield height (the triple product of `b − a`, `s u − a`, `s v − a` is `s (s − 1) P` with an exact `P ≠ 0`), the coverage of the hexagon–hexagon edges by `hhE` and the touch points
(`hhE_cover`, `touch_mid`, by `decide +kernel`); and `h_planes` follows by matching `H`'s 102 planes one to one, up to
positive factors, with `jtI`'s 90 and the 12 pentagon planes (`planes_match`); `pk5_plane` names the pentagon plane that
cuts off each five-fold pole.

## Checks

* Full build (`lake build`) on a Linux machine; only the standard axioms `propext`, `Classical.choice`, `Quot.sound`
  (or a subset) for all 53 compared theorems (`#print axioms`).
* No `sorry`, `admit`, `native_decide` or `axiom` outside `Challenge.lean`.
* Controls (run during development, not part of this repository): 56 altered statements, each rejected: the 53
  compared statements each altered (another solid, a wrong count, shape, side, angle, distance, radius, edge, volume,
  sphere, scale, height, direction, incidence, plane match, coverage, touch point or Euler sum) and three exact checks with one number changed (a pole
  one unit off; a five-fold corner among `H`'s corners; a five-fold corner on `H`'s side of its pentagon plane).
* `scripts/verify-comparator.sh`: the local comparator accepts `Solution.lean` against `Challenge.lean` with Lean's
  kernel, NanoDa and con-ron (`CON_RON_JOBS` limits con-ron's jobs on small machines).
* `Challenge.lean` and `Solution.lean` are generated by `scripts/mk_challenge.py`; `scripts/check-lean-sources.py`
  checks the module headers and line limits.

## Credits

The DICTO Truncated-Icosahedral Hecatodihedron, its finding as a stage of the Spheres of Dharma, the Shields, the name,
and the DICTO Ogdoecontahedron and DICTO Hecatogdoecontahedron are DICTO's. The truncated icosahedron, the pentakis
dodecahedron and their compound, the joined truncated icosahedron (combinatorially the rhombic enneacontahedron; here 30 of its faces are rhombi and 60 are kites), the rectified truncated
icosahedron (C. S. Kaplan) and Conway's notation are known (Wikipedia; MathWorld; D. McCooey; G. W. Hart), as the paper
states. Mathlib and the Lean FRO toolchain.

## Building

```
lake exe cache get
lake build
scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The entry is submitted through Palomar's form,
https://submit.palomar-registry.org/. The largest module (`DictoNesting/Cycle/St_h.lean`)
needs about 12 GB of memory and half an hour.

## Licence

Apache-2.0 (the Lean code). The paper is CC BY-SA 4.0.
