module

public import Grp7.Rec009
public import DictoNesting.Vol.H

@[expose] public section

/-!
# Record 016 (The DICTO Truncated-Icosahedral Hecatodihedron `H`): faces, edges, angles, distances, volume

Frame: the golden cycle's (corners × 228; the paper's units are this frame divided by 228). Proved: each face's listed
corners (`VolH.fL`, in cyclic order, from the volume certificate) are exactly the corners on that face plane; the 12
five-cornered faces are regular pentagons (equal sides, equal diagonals), the 30 four-cornered faces rhombi (four equal
sides), the 60 triangles isosceles and not equilateral (`face_shapes`, `face_counts`); squared sides `1/φ²` (pentagons,
the triangles' bases) and `33/4 − 7√5/2` (rhombi, the triangles' legs; ≈ 0.65097²) in the paper's units; 180 edges
(`edge_count`: pairs of corners on two common face planes); exactly two dihedral angles, normal-angle cosines² `(17 + 9φ)/36`
on 120 edges (≈ 159.45°) and `(43 − φ)/45` on 60 (≈ 163.53°) (`dihedral`); 90 faces at distance `3/2` and 12 at
`√((43 − φ)/20)` ≈ 1.4384 (`face_dist`), so no insphere (`no_insphere`); every face plane is one of `jtI`'s 90 planes or one
of `TI`'s 12 pentagon planes (`planes_jti_ti`); volume `(189√5 − 365)/4` ≈ 14.4042 in the paper's units (`volume_unit`).
Polar and compound: `PolarPairs/HO.lean` and `Grp7.Rec009`.

With Claude (Anthropic).
-/

namespace Grp7.Rec016

open Set DictoHeptahedraProof DictoNesting MeasureTheory DehnCanon.Library
open scoped Pointwise

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def d2 (u v : ZV) : ZP := zvDot (zvSub u v) (zvSub u v)
/-- Pentagon side² and diagonal², rhombus side², in the frame (× 228²). -/
def sP : ZP := (103968, -51984)
def dP : ZP := zpMul (zpMul (0, 1) (0, 1)) sP
def sR : ZP := (610812, -363888)

def nOn (i : Fin 102) : ℕ := ((List.finRange 80).filter fun j => decide (zvDot (hA i) (hP j) = hB i)).length

/-- The listed corners of each face lie on its plane, and the list is as long as the number of corners on the plane; no
corner is listed twice (`face_shapes`, `rhombus_diags`: no side or diagonal is zero), so they are all the corners on it. -/
theorem fL_on : (∀ i, ∀ j ∈ VolH.fL i, zvDot (hA i) (hP j) = hB i) ∧ (∀ i, (VolH.fL i).length = nOn i) := by
  constructor <;> decide +kernel

def side (i : Fin 102) (k : ℕ) : ZP :=
  d2 (hP ((VolH.fL i).getD k 0)) (hP ((VolH.fL i).getD ((k + 1) % (VolH.fL i).length) 0))
def diag (i : Fin 102) (k : ℕ) : ZP :=
  d2 (hP ((VolH.fL i).getD k 0)) (hP ((VolH.fL i).getD ((k + 2) % (VolH.fL i).length) 0))

/-- **Face shapes**: regular pentagons (side² `sP`, diagonal² `φ² sP`), rhombi (side² `sR`), isosceles triangles
(two legs `sR`, base `sP`, `sR ≠ sP`). -/
theorem face_shapes : ∀ i,
    ((VolH.fL i).length = 5 ∧ (∀ k < 5, side i k = sP ∧ diag i k = dP)) ∨
    ((VolH.fL i).length = 4 ∧ (∀ k < 4, side i k = sR)) ∨
    ((VolH.fL i).length = 3 ∧ ((side i 0 = sP ∧ side i 1 = sR ∧ side i 2 = sR) ∨
      (side i 0 = sR ∧ side i 1 = sP ∧ side i 2 = sR) ∨ (side i 0 = sR ∧ side i 1 = sR ∧ side i 2 = sP))) := by
  decide +kernel

theorem sR_ne_sP : sR ≠ sP := by decide

theorem face_counts : ((List.finRange 102).filter fun i => decide ((VolH.fL i).length = 5)).length = 12 ∧
    ((List.finRange 102).filter fun i => decide ((VolH.fL i).length = 4)).length = 30 ∧
    ((List.finRange 102).filter fun i => decide ((VolH.fL i).length = 3)).length = 60 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- In the paper's units: `sP / 228² = 2 − φ = 1/φ²`, `sR / 228² = 47/4 − 7φ = 33/4 − 7√5/2`. -/
theorem sides_unit : ev sP / 228 ^ 2 = 2 - gold ∧ ev sR / 228 ^ 2 = 33 / 4 - 7 * Real.sqrt 5 / 2 := by
  constructor <;> · simp only [sP, sR, ev, gold]; push_cast; ring

/-- The faces through each corner. -/
def inc : Fin 80 → List (Fin 102) := ![[10, 33, 46, 69, 78, 89], [52, 53, 54, 94, 95, 96], [1, 2, 60, 88], [1, 45, 48, 81, 88, 91], [2, 14, 44, 62, 64, 88], [44, 45, 88, 90], [8, 37, 41, 65, 77, 84], [4, 25, 28, 66, 73, 76], [31, 32, 57, 67, 87, 98], [13, 36, 55, 68, 86, 97], [6, 53, 60, 96], [0, 53, 60, 94], [20, 46, 69, 90], [46, 47, 89, 90], [3, 13, 63, 68], [30, 31, 85, 87], [4, 5, 63, 73], [40, 41, 84, 85], [0, 1, 60, 91], [2, 6, 60, 64], [45, 47, 81, 90], [20, 44, 62, 90], [33, 34, 69, 99], [10, 11, 80, 89], [39, 54, 83, 96], [15, 52, 74, 94], [43, 57, 87, 99], [19, 36, 68, 80], [3, 5, 63, 92], [30, 40, 61, 85], [37, 38, 83, 84], [25, 26, 73, 74], [4, 12, 63, 66], [29, 41, 77, 85], [12, 13, 63, 97], [29, 31, 67, 85], [3, 19, 50, 68, 70, 92], [17, 30, 43, 61, 79, 87], [33, 56, 78, 99], [10, 35, 78, 80], [24, 54, 83, 95], [7, 52, 74, 95], [5, 26, 51, 73, 82, 92], [22, 38, 40, 61, 72, 84], [48, 49, 91, 93], [14, 23, 64, 71], [21, 48, 81, 93], [14, 18, 62, 71], [34, 43, 79, 99], [11, 19, 70, 80], [50, 51, 92, 93], [17, 22, 61, 71], [38, 39, 72, 83], [15, 26, 74, 82], [56, 57, 98, 99], [35, 36, 80, 86], [24, 37, 65, 83], [7, 25, 74, 76], [16, 28, 66, 75], [8, 9, 75, 77], [55, 59, 97, 101], [32, 58, 67, 101], [21, 50, 70, 93], [17, 18, 71, 79], [49, 51, 82, 93], [22, 23, 71, 72], [8, 27, 65, 75], [27, 28, 75, 76], [32, 42, 98, 101], [42, 55, 86, 101], [6, 23, 39, 64, 72, 96], [0, 15, 49, 82, 91, 94], [18, 20, 34, 62, 69, 79], [11, 21, 47, 70, 81, 89], [9, 16, 75, 100], [12, 16, 59, 66, 97, 100], [9, 29, 58, 67, 77, 100], [58, 59, 100, 101], [35, 42, 56, 78, 86, 98], [7, 24, 27, 65, 76, 95]]

/-- `inc j` lists exactly the face planes of `H` through corner `j`. -/
theorem inc_ok : ∀ j i, i ∈ inc j ↔ zvDot (hA i) (hP j) = hB i := by decide +kernel

def common (j k : Fin 80) : List (Fin 102) := (inc j).filter fun i => decide (i ∈ inc k)
def edges : List (Fin 80 × Fin 80) :=
  ((List.finRange 80).flatMap fun j => (List.finRange 80).map fun k => (j, k)).filter
    fun e => decide (e.1 < e.2) && decide (2 ≤ (common e.1 e.2).length)

/-- **The listed order is the boundary order**: any two consecutive corners of a face's list (`VolH.fL`, cyclically)
lie on two common face planes, so the segment between them is an edge of the face and of `H`. -/
theorem fL_cyc : ∀ i, ∀ k < (VolH.fL i).length,
    2 ≤ (common ((VolH.fL i).getD k 0) ((VolH.fL i).getD ((k + 1) % (VolH.fL i).length) 0)).length := by
  decide +kernel

/-- The edge list written out (each later check reads it instead of filtering the 6400 pairs again). -/
def edgesL : List (Fin 80 × Fin 80) := [(0, 12), (0, 13), (0, 22), (0, 23), (0, 38), (0, 39), (1, 10), (1, 11), (1, 24), (1, 25), (1, 40), (1, 41), (2, 3), (2, 4), (2, 18), (2, 19), (3, 5), (3, 18), (3, 20), (3, 44), (3, 46), (4, 5), (4, 19), (4, 21), (4, 45), (4, 47), (5, 20), (5, 21), (6, 17), (6, 30), (6, 33), (6, 56), (6, 59), (6, 66), (7, 16), (7, 31), (7, 32), (7, 57), (7, 58), (7, 67), (8, 15), (8, 26), (8, 35), (8, 54), (8, 61), (8, 68), (9, 14), (9, 27), (9, 34), (9, 55), (9, 60), (9, 69), (10, 11), (10, 19), (10, 70), (11, 18), (11, 71), (12, 13), (12, 21), (12, 72), (13, 20), (13, 73), (14, 28), (14, 34), (14, 36), (15, 29), (15, 35), (15, 37), (16, 28), (16, 32), (16, 42), (17, 29), (17, 33), (17, 43), (18, 71), (19, 70), (20, 73), (21, 72), (22, 38), (22, 48), (22, 72), (23, 39), (23, 49), (23, 73), (24, 40), (24, 52), (24, 70), (25, 41), (25, 53), (25, 71), (26, 37), (26, 48), (26, 54), (27, 36), (27, 49), (27, 55), (28, 36), (28, 42), (29, 37), (29, 43), (30, 43), (30, 52), (30, 56), (31, 42), (31, 53), (31, 57), (32, 34), (32, 75), (33, 35), (33, 76), (34, 75), (35, 76), (36, 49), (36, 50), (36, 62), (37, 48), (37, 51), (37, 63), (38, 54), (38, 78), (39, 55), (39, 78), (40, 56), (40, 79), (41, 57), (41, 79), (42, 50), (42, 53), (42, 64), (43, 51), (43, 52), (43, 65), (44, 46), (44, 64), (44, 71), (45, 47), (45, 65), (45, 70), (46, 62), (46, 73), (47, 63), (47, 72), (48, 72), (49, 73), (50, 62), (50, 64), (51, 63), (51, 65), (52, 70), (53, 71), (54, 78), (55, 78), (56, 79), (57, 79), (58, 67), (58, 74), (58, 75), (59, 66), (59, 74), (59, 76), (60, 69), (60, 75), (60, 77), (61, 68), (61, 76), (61, 77), (62, 73), (63, 72), (64, 71), (65, 70), (66, 67), (66, 79), (67, 79), (68, 69), (68, 78), (69, 78), (74, 75), (74, 76), (75, 77), (76, 77)]

set_option maxHeartbeats 0 in
theorem edges_eq : edges = edgesL := by decide +kernel

def cosB (e : Fin 80 × Fin 80) (v : ZP) (d : ℕ) : Bool :=
  let f := (common e.1 e.2).getD 0 0; let g := (common e.1 e.2).getD 1 0
  let c := zvDot (hA f) (hA g)
  zpPos c && decide (zpMul ((d : ℤ), 0) (zpMul c c) = zpMul v (zpMul (zvDot (hA f) (hA f)) (zvDot (hA g) (hA g))))

/-- Each edge separately: its two normal-angle tests and its two common faces (one small kernel check per edge). -/
theorem dE0 : cosB (0, 12) (17, 9) 36 = true ∧ cosB (0, 12) (43, -1) 45 = false ∧ (common 0 12).length = 2 := by decide +kernel
theorem dE1 : cosB (0, 13) (17, 9) 36 = true ∧ cosB (0, 13) (43, -1) 45 = false ∧ (common 0 13).length = 2 := by decide +kernel
theorem dE2 : cosB (0, 22) (17, 9) 36 = true ∧ cosB (0, 22) (43, -1) 45 = false ∧ (common 0 22).length = 2 := by decide +kernel
theorem dE3 : cosB (0, 23) (17, 9) 36 = true ∧ cosB (0, 23) (43, -1) 45 = false ∧ (common 0 23).length = 2 := by decide +kernel
theorem dE4 : cosB (0, 38) (17, 9) 36 = true ∧ cosB (0, 38) (43, -1) 45 = false ∧ (common 0 38).length = 2 := by decide +kernel
theorem dE5 : cosB (0, 39) (17, 9) 36 = true ∧ cosB (0, 39) (43, -1) 45 = false ∧ (common 0 39).length = 2 := by decide +kernel
theorem dE6 : cosB (1, 10) (17, 9) 36 = true ∧ cosB (1, 10) (43, -1) 45 = false ∧ (common 1 10).length = 2 := by decide +kernel
theorem dE7 : cosB (1, 11) (17, 9) 36 = true ∧ cosB (1, 11) (43, -1) 45 = false ∧ (common 1 11).length = 2 := by decide +kernel
theorem dE8 : cosB (1, 24) (17, 9) 36 = true ∧ cosB (1, 24) (43, -1) 45 = false ∧ (common 1 24).length = 2 := by decide +kernel
theorem dE9 : cosB (1, 25) (17, 9) 36 = true ∧ cosB (1, 25) (43, -1) 45 = false ∧ (common 1 25).length = 2 := by decide +kernel
theorem dE10 : cosB (1, 40) (17, 9) 36 = true ∧ cosB (1, 40) (43, -1) 45 = false ∧ (common 1 40).length = 2 := by decide +kernel
theorem dE11 : cosB (1, 41) (17, 9) 36 = true ∧ cosB (1, 41) (43, -1) 45 = false ∧ (common 1 41).length = 2 := by decide +kernel
theorem dE12 : cosB (2, 3) (17, 9) 36 = true ∧ cosB (2, 3) (43, -1) 45 = false ∧ (common 2 3).length = 2 := by decide +kernel
theorem dE13 : cosB (2, 4) (17, 9) 36 = true ∧ cosB (2, 4) (43, -1) 45 = false ∧ (common 2 4).length = 2 := by decide +kernel
theorem dE14 : cosB (2, 18) (17, 9) 36 = false ∧ cosB (2, 18) (43, -1) 45 = true ∧ (common 2 18).length = 2 := by decide +kernel
theorem dE15 : cosB (2, 19) (17, 9) 36 = false ∧ cosB (2, 19) (43, -1) 45 = true ∧ (common 2 19).length = 2 := by decide +kernel
theorem dE16 : cosB (3, 5) (17, 9) 36 = true ∧ cosB (3, 5) (43, -1) 45 = false ∧ (common 3 5).length = 2 := by decide +kernel
theorem dE17 : cosB (3, 18) (17, 9) 36 = true ∧ cosB (3, 18) (43, -1) 45 = false ∧ (common 3 18).length = 2 := by decide +kernel
theorem dE18 : cosB (3, 20) (17, 9) 36 = true ∧ cosB (3, 20) (43, -1) 45 = false ∧ (common 3 20).length = 2 := by decide +kernel
theorem dE19 : cosB (3, 44) (17, 9) 36 = true ∧ cosB (3, 44) (43, -1) 45 = false ∧ (common 3 44).length = 2 := by decide +kernel
theorem dE20 : cosB (3, 46) (17, 9) 36 = true ∧ cosB (3, 46) (43, -1) 45 = false ∧ (common 3 46).length = 2 := by decide +kernel
theorem dE21 : cosB (4, 5) (17, 9) 36 = true ∧ cosB (4, 5) (43, -1) 45 = false ∧ (common 4 5).length = 2 := by decide +kernel
theorem dE22 : cosB (4, 19) (17, 9) 36 = true ∧ cosB (4, 19) (43, -1) 45 = false ∧ (common 4 19).length = 2 := by decide +kernel
theorem dE23 : cosB (4, 21) (17, 9) 36 = true ∧ cosB (4, 21) (43, -1) 45 = false ∧ (common 4 21).length = 2 := by decide +kernel
theorem dE24 : cosB (4, 45) (17, 9) 36 = true ∧ cosB (4, 45) (43, -1) 45 = false ∧ (common 4 45).length = 2 := by decide +kernel
theorem dE25 : cosB (4, 47) (17, 9) 36 = true ∧ cosB (4, 47) (43, -1) 45 = false ∧ (common 4 47).length = 2 := by decide +kernel
theorem dE26 : cosB (5, 20) (17, 9) 36 = false ∧ cosB (5, 20) (43, -1) 45 = true ∧ (common 5 20).length = 2 := by decide +kernel
theorem dE27 : cosB (5, 21) (17, 9) 36 = false ∧ cosB (5, 21) (43, -1) 45 = true ∧ (common 5 21).length = 2 := by decide +kernel
theorem dE28 : cosB (6, 17) (17, 9) 36 = true ∧ cosB (6, 17) (43, -1) 45 = false ∧ (common 6 17).length = 2 := by decide +kernel
theorem dE29 : cosB (6, 30) (17, 9) 36 = true ∧ cosB (6, 30) (43, -1) 45 = false ∧ (common 6 30).length = 2 := by decide +kernel
theorem dE30 : cosB (6, 33) (17, 9) 36 = true ∧ cosB (6, 33) (43, -1) 45 = false ∧ (common 6 33).length = 2 := by decide +kernel
theorem dE31 : cosB (6, 56) (17, 9) 36 = true ∧ cosB (6, 56) (43, -1) 45 = false ∧ (common 6 56).length = 2 := by decide +kernel
theorem dE32 : cosB (6, 59) (17, 9) 36 = true ∧ cosB (6, 59) (43, -1) 45 = false ∧ (common 6 59).length = 2 := by decide +kernel
theorem dE33 : cosB (6, 66) (17, 9) 36 = true ∧ cosB (6, 66) (43, -1) 45 = false ∧ (common 6 66).length = 2 := by decide +kernel
theorem dE34 : cosB (7, 16) (17, 9) 36 = true ∧ cosB (7, 16) (43, -1) 45 = false ∧ (common 7 16).length = 2 := by decide +kernel
theorem dE35 : cosB (7, 31) (17, 9) 36 = true ∧ cosB (7, 31) (43, -1) 45 = false ∧ (common 7 31).length = 2 := by decide +kernel
theorem dE36 : cosB (7, 32) (17, 9) 36 = true ∧ cosB (7, 32) (43, -1) 45 = false ∧ (common 7 32).length = 2 := by decide +kernel
theorem dE37 : cosB (7, 57) (17, 9) 36 = true ∧ cosB (7, 57) (43, -1) 45 = false ∧ (common 7 57).length = 2 := by decide +kernel
theorem dE38 : cosB (7, 58) (17, 9) 36 = true ∧ cosB (7, 58) (43, -1) 45 = false ∧ (common 7 58).length = 2 := by decide +kernel
theorem dE39 : cosB (7, 67) (17, 9) 36 = true ∧ cosB (7, 67) (43, -1) 45 = false ∧ (common 7 67).length = 2 := by decide +kernel
theorem dE40 : cosB (8, 15) (17, 9) 36 = true ∧ cosB (8, 15) (43, -1) 45 = false ∧ (common 8 15).length = 2 := by decide +kernel
theorem dE41 : cosB (8, 26) (17, 9) 36 = true ∧ cosB (8, 26) (43, -1) 45 = false ∧ (common 8 26).length = 2 := by decide +kernel
theorem dE42 : cosB (8, 35) (17, 9) 36 = true ∧ cosB (8, 35) (43, -1) 45 = false ∧ (common 8 35).length = 2 := by decide +kernel
theorem dE43 : cosB (8, 54) (17, 9) 36 = true ∧ cosB (8, 54) (43, -1) 45 = false ∧ (common 8 54).length = 2 := by decide +kernel
theorem dE44 : cosB (8, 61) (17, 9) 36 = true ∧ cosB (8, 61) (43, -1) 45 = false ∧ (common 8 61).length = 2 := by decide +kernel
theorem dE45 : cosB (8, 68) (17, 9) 36 = true ∧ cosB (8, 68) (43, -1) 45 = false ∧ (common 8 68).length = 2 := by decide +kernel
theorem dE46 : cosB (9, 14) (17, 9) 36 = true ∧ cosB (9, 14) (43, -1) 45 = false ∧ (common 9 14).length = 2 := by decide +kernel
theorem dE47 : cosB (9, 27) (17, 9) 36 = true ∧ cosB (9, 27) (43, -1) 45 = false ∧ (common 9 27).length = 2 := by decide +kernel
theorem dE48 : cosB (9, 34) (17, 9) 36 = true ∧ cosB (9, 34) (43, -1) 45 = false ∧ (common 9 34).length = 2 := by decide +kernel
theorem dE49 : cosB (9, 55) (17, 9) 36 = true ∧ cosB (9, 55) (43, -1) 45 = false ∧ (common 9 55).length = 2 := by decide +kernel
theorem dE50 : cosB (9, 60) (17, 9) 36 = true ∧ cosB (9, 60) (43, -1) 45 = false ∧ (common 9 60).length = 2 := by decide +kernel
theorem dE51 : cosB (9, 69) (17, 9) 36 = true ∧ cosB (9, 69) (43, -1) 45 = false ∧ (common 9 69).length = 2 := by decide +kernel
theorem dE52 : cosB (10, 11) (17, 9) 36 = false ∧ cosB (10, 11) (43, -1) 45 = true ∧ (common 10 11).length = 2 := by decide +kernel
theorem dE53 : cosB (10, 19) (17, 9) 36 = false ∧ cosB (10, 19) (43, -1) 45 = true ∧ (common 10 19).length = 2 := by decide +kernel
theorem dE54 : cosB (10, 70) (17, 9) 36 = true ∧ cosB (10, 70) (43, -1) 45 = false ∧ (common 10 70).length = 2 := by decide +kernel
theorem dE55 : cosB (11, 18) (17, 9) 36 = false ∧ cosB (11, 18) (43, -1) 45 = true ∧ (common 11 18).length = 2 := by decide +kernel
theorem dE56 : cosB (11, 71) (17, 9) 36 = true ∧ cosB (11, 71) (43, -1) 45 = false ∧ (common 11 71).length = 2 := by decide +kernel
theorem dE57 : cosB (12, 13) (17, 9) 36 = false ∧ cosB (12, 13) (43, -1) 45 = true ∧ (common 12 13).length = 2 := by decide +kernel
theorem dE58 : cosB (12, 21) (17, 9) 36 = false ∧ cosB (12, 21) (43, -1) 45 = true ∧ (common 12 21).length = 2 := by decide +kernel
theorem dE59 : cosB (12, 72) (17, 9) 36 = true ∧ cosB (12, 72) (43, -1) 45 = false ∧ (common 12 72).length = 2 := by decide +kernel
theorem dE60 : cosB (13, 20) (17, 9) 36 = false ∧ cosB (13, 20) (43, -1) 45 = true ∧ (common 13 20).length = 2 := by decide +kernel
theorem dE61 : cosB (13, 73) (17, 9) 36 = true ∧ cosB (13, 73) (43, -1) 45 = false ∧ (common 13 73).length = 2 := by decide +kernel
theorem dE62 : cosB (14, 28) (17, 9) 36 = false ∧ cosB (14, 28) (43, -1) 45 = true ∧ (common 14 28).length = 2 := by decide +kernel
theorem dE63 : cosB (14, 34) (17, 9) 36 = false ∧ cosB (14, 34) (43, -1) 45 = true ∧ (common 14 34).length = 2 := by decide +kernel
theorem dE64 : cosB (14, 36) (17, 9) 36 = true ∧ cosB (14, 36) (43, -1) 45 = false ∧ (common 14 36).length = 2 := by decide +kernel
theorem dE65 : cosB (15, 29) (17, 9) 36 = false ∧ cosB (15, 29) (43, -1) 45 = true ∧ (common 15 29).length = 2 := by decide +kernel
theorem dE66 : cosB (15, 35) (17, 9) 36 = false ∧ cosB (15, 35) (43, -1) 45 = true ∧ (common 15 35).length = 2 := by decide +kernel
theorem dE67 : cosB (15, 37) (17, 9) 36 = true ∧ cosB (15, 37) (43, -1) 45 = false ∧ (common 15 37).length = 2 := by decide +kernel
theorem dE68 : cosB (16, 28) (17, 9) 36 = false ∧ cosB (16, 28) (43, -1) 45 = true ∧ (common 16 28).length = 2 := by decide +kernel
theorem dE69 : cosB (16, 32) (17, 9) 36 = false ∧ cosB (16, 32) (43, -1) 45 = true ∧ (common 16 32).length = 2 := by decide +kernel
theorem dE70 : cosB (16, 42) (17, 9) 36 = true ∧ cosB (16, 42) (43, -1) 45 = false ∧ (common 16 42).length = 2 := by decide +kernel
theorem dE71 : cosB (17, 29) (17, 9) 36 = false ∧ cosB (17, 29) (43, -1) 45 = true ∧ (common 17 29).length = 2 := by decide +kernel
theorem dE72 : cosB (17, 33) (17, 9) 36 = false ∧ cosB (17, 33) (43, -1) 45 = true ∧ (common 17 33).length = 2 := by decide +kernel
theorem dE73 : cosB (17, 43) (17, 9) 36 = true ∧ cosB (17, 43) (43, -1) 45 = false ∧ (common 17 43).length = 2 := by decide +kernel
theorem dE74 : cosB (18, 71) (17, 9) 36 = true ∧ cosB (18, 71) (43, -1) 45 = false ∧ (common 18 71).length = 2 := by decide +kernel
theorem dE75 : cosB (19, 70) (17, 9) 36 = true ∧ cosB (19, 70) (43, -1) 45 = false ∧ (common 19 70).length = 2 := by decide +kernel
theorem dE76 : cosB (20, 73) (17, 9) 36 = true ∧ cosB (20, 73) (43, -1) 45 = false ∧ (common 20 73).length = 2 := by decide +kernel
theorem dE77 : cosB (21, 72) (17, 9) 36 = true ∧ cosB (21, 72) (43, -1) 45 = false ∧ (common 21 72).length = 2 := by decide +kernel
theorem dE78 : cosB (22, 38) (17, 9) 36 = false ∧ cosB (22, 38) (43, -1) 45 = true ∧ (common 22 38).length = 2 := by decide +kernel
theorem dE79 : cosB (22, 48) (17, 9) 36 = false ∧ cosB (22, 48) (43, -1) 45 = true ∧ (common 22 48).length = 2 := by decide +kernel
theorem dE80 : cosB (22, 72) (17, 9) 36 = true ∧ cosB (22, 72) (43, -1) 45 = false ∧ (common 22 72).length = 2 := by decide +kernel
theorem dE81 : cosB (23, 39) (17, 9) 36 = false ∧ cosB (23, 39) (43, -1) 45 = true ∧ (common 23 39).length = 2 := by decide +kernel
theorem dE82 : cosB (23, 49) (17, 9) 36 = false ∧ cosB (23, 49) (43, -1) 45 = true ∧ (common 23 49).length = 2 := by decide +kernel
theorem dE83 : cosB (23, 73) (17, 9) 36 = true ∧ cosB (23, 73) (43, -1) 45 = false ∧ (common 23 73).length = 2 := by decide +kernel
theorem dE84 : cosB (24, 40) (17, 9) 36 = false ∧ cosB (24, 40) (43, -1) 45 = true ∧ (common 24 40).length = 2 := by decide +kernel
theorem dE85 : cosB (24, 52) (17, 9) 36 = false ∧ cosB (24, 52) (43, -1) 45 = true ∧ (common 24 52).length = 2 := by decide +kernel
theorem dE86 : cosB (24, 70) (17, 9) 36 = true ∧ cosB (24, 70) (43, -1) 45 = false ∧ (common 24 70).length = 2 := by decide +kernel
theorem dE87 : cosB (25, 41) (17, 9) 36 = false ∧ cosB (25, 41) (43, -1) 45 = true ∧ (common 25 41).length = 2 := by decide +kernel
theorem dE88 : cosB (25, 53) (17, 9) 36 = false ∧ cosB (25, 53) (43, -1) 45 = true ∧ (common 25 53).length = 2 := by decide +kernel
theorem dE89 : cosB (25, 71) (17, 9) 36 = true ∧ cosB (25, 71) (43, -1) 45 = false ∧ (common 25 71).length = 2 := by decide +kernel
theorem dE90 : cosB (26, 37) (17, 9) 36 = true ∧ cosB (26, 37) (43, -1) 45 = false ∧ (common 26 37).length = 2 := by decide +kernel
theorem dE91 : cosB (26, 48) (17, 9) 36 = false ∧ cosB (26, 48) (43, -1) 45 = true ∧ (common 26 48).length = 2 := by decide +kernel
theorem dE92 : cosB (26, 54) (17, 9) 36 = false ∧ cosB (26, 54) (43, -1) 45 = true ∧ (common 26 54).length = 2 := by decide +kernel
theorem dE93 : cosB (27, 36) (17, 9) 36 = true ∧ cosB (27, 36) (43, -1) 45 = false ∧ (common 27 36).length = 2 := by decide +kernel
theorem dE94 : cosB (27, 49) (17, 9) 36 = false ∧ cosB (27, 49) (43, -1) 45 = true ∧ (common 27 49).length = 2 := by decide +kernel
theorem dE95 : cosB (27, 55) (17, 9) 36 = false ∧ cosB (27, 55) (43, -1) 45 = true ∧ (common 27 55).length = 2 := by decide +kernel
theorem dE96 : cosB (28, 36) (17, 9) 36 = true ∧ cosB (28, 36) (43, -1) 45 = false ∧ (common 28 36).length = 2 := by decide +kernel
theorem dE97 : cosB (28, 42) (17, 9) 36 = true ∧ cosB (28, 42) (43, -1) 45 = false ∧ (common 28 42).length = 2 := by decide +kernel
theorem dE98 : cosB (29, 37) (17, 9) 36 = true ∧ cosB (29, 37) (43, -1) 45 = false ∧ (common 29 37).length = 2 := by decide +kernel
theorem dE99 : cosB (29, 43) (17, 9) 36 = true ∧ cosB (29, 43) (43, -1) 45 = false ∧ (common 29 43).length = 2 := by decide +kernel
theorem dE100 : cosB (30, 43) (17, 9) 36 = true ∧ cosB (30, 43) (43, -1) 45 = false ∧ (common 30 43).length = 2 := by decide +kernel
theorem dE101 : cosB (30, 52) (17, 9) 36 = false ∧ cosB (30, 52) (43, -1) 45 = true ∧ (common 30 52).length = 2 := by decide +kernel
theorem dE102 : cosB (30, 56) (17, 9) 36 = false ∧ cosB (30, 56) (43, -1) 45 = true ∧ (common 30 56).length = 2 := by decide +kernel
theorem dE103 : cosB (31, 42) (17, 9) 36 = true ∧ cosB (31, 42) (43, -1) 45 = false ∧ (common 31 42).length = 2 := by decide +kernel
theorem dE104 : cosB (31, 53) (17, 9) 36 = false ∧ cosB (31, 53) (43, -1) 45 = true ∧ (common 31 53).length = 2 := by decide +kernel
theorem dE105 : cosB (31, 57) (17, 9) 36 = false ∧ cosB (31, 57) (43, -1) 45 = true ∧ (common 31 57).length = 2 := by decide +kernel
theorem dE106 : cosB (32, 34) (17, 9) 36 = false ∧ cosB (32, 34) (43, -1) 45 = true ∧ (common 32 34).length = 2 := by decide +kernel
theorem dE107 : cosB (32, 75) (17, 9) 36 = true ∧ cosB (32, 75) (43, -1) 45 = false ∧ (common 32 75).length = 2 := by decide +kernel
theorem dE108 : cosB (33, 35) (17, 9) 36 = false ∧ cosB (33, 35) (43, -1) 45 = true ∧ (common 33 35).length = 2 := by decide +kernel
theorem dE109 : cosB (33, 76) (17, 9) 36 = true ∧ cosB (33, 76) (43, -1) 45 = false ∧ (common 33 76).length = 2 := by decide +kernel
theorem dE110 : cosB (34, 75) (17, 9) 36 = true ∧ cosB (34, 75) (43, -1) 45 = false ∧ (common 34 75).length = 2 := by decide +kernel
theorem dE111 : cosB (35, 76) (17, 9) 36 = true ∧ cosB (35, 76) (43, -1) 45 = false ∧ (common 35 76).length = 2 := by decide +kernel
theorem dE112 : cosB (36, 49) (17, 9) 36 = true ∧ cosB (36, 49) (43, -1) 45 = false ∧ (common 36 49).length = 2 := by decide +kernel
theorem dE113 : cosB (36, 50) (17, 9) 36 = true ∧ cosB (36, 50) (43, -1) 45 = false ∧ (common 36 50).length = 2 := by decide +kernel
theorem dE114 : cosB (36, 62) (17, 9) 36 = true ∧ cosB (36, 62) (43, -1) 45 = false ∧ (common 36 62).length = 2 := by decide +kernel
theorem dE115 : cosB (37, 48) (17, 9) 36 = true ∧ cosB (37, 48) (43, -1) 45 = false ∧ (common 37 48).length = 2 := by decide +kernel
theorem dE116 : cosB (37, 51) (17, 9) 36 = true ∧ cosB (37, 51) (43, -1) 45 = false ∧ (common 37 51).length = 2 := by decide +kernel
theorem dE117 : cosB (37, 63) (17, 9) 36 = true ∧ cosB (37, 63) (43, -1) 45 = false ∧ (common 37 63).length = 2 := by decide +kernel
theorem dE118 : cosB (38, 54) (17, 9) 36 = false ∧ cosB (38, 54) (43, -1) 45 = true ∧ (common 38 54).length = 2 := by decide +kernel
theorem dE119 : cosB (38, 78) (17, 9) 36 = true ∧ cosB (38, 78) (43, -1) 45 = false ∧ (common 38 78).length = 2 := by decide +kernel
theorem dE120 : cosB (39, 55) (17, 9) 36 = false ∧ cosB (39, 55) (43, -1) 45 = true ∧ (common 39 55).length = 2 := by decide +kernel
theorem dE121 : cosB (39, 78) (17, 9) 36 = true ∧ cosB (39, 78) (43, -1) 45 = false ∧ (common 39 78).length = 2 := by decide +kernel
theorem dE122 : cosB (40, 56) (17, 9) 36 = false ∧ cosB (40, 56) (43, -1) 45 = true ∧ (common 40 56).length = 2 := by decide +kernel
theorem dE123 : cosB (40, 79) (17, 9) 36 = true ∧ cosB (40, 79) (43, -1) 45 = false ∧ (common 40 79).length = 2 := by decide +kernel
theorem dE124 : cosB (41, 57) (17, 9) 36 = false ∧ cosB (41, 57) (43, -1) 45 = true ∧ (common 41 57).length = 2 := by decide +kernel
theorem dE125 : cosB (41, 79) (17, 9) 36 = true ∧ cosB (41, 79) (43, -1) 45 = false ∧ (common 41 79).length = 2 := by decide +kernel
theorem dE126 : cosB (42, 50) (17, 9) 36 = true ∧ cosB (42, 50) (43, -1) 45 = false ∧ (common 42 50).length = 2 := by decide +kernel
theorem dE127 : cosB (42, 53) (17, 9) 36 = true ∧ cosB (42, 53) (43, -1) 45 = false ∧ (common 42 53).length = 2 := by decide +kernel
theorem dE128 : cosB (42, 64) (17, 9) 36 = true ∧ cosB (42, 64) (43, -1) 45 = false ∧ (common 42 64).length = 2 := by decide +kernel
theorem dE129 : cosB (43, 51) (17, 9) 36 = true ∧ cosB (43, 51) (43, -1) 45 = false ∧ (common 43 51).length = 2 := by decide +kernel
theorem dE130 : cosB (43, 52) (17, 9) 36 = true ∧ cosB (43, 52) (43, -1) 45 = false ∧ (common 43 52).length = 2 := by decide +kernel
theorem dE131 : cosB (43, 65) (17, 9) 36 = true ∧ cosB (43, 65) (43, -1) 45 = false ∧ (common 43 65).length = 2 := by decide +kernel
theorem dE132 : cosB (44, 46) (17, 9) 36 = false ∧ cosB (44, 46) (43, -1) 45 = true ∧ (common 44 46).length = 2 := by decide +kernel
theorem dE133 : cosB (44, 64) (17, 9) 36 = false ∧ cosB (44, 64) (43, -1) 45 = true ∧ (common 44 64).length = 2 := by decide +kernel
theorem dE134 : cosB (44, 71) (17, 9) 36 = true ∧ cosB (44, 71) (43, -1) 45 = false ∧ (common 44 71).length = 2 := by decide +kernel
theorem dE135 : cosB (45, 47) (17, 9) 36 = false ∧ cosB (45, 47) (43, -1) 45 = true ∧ (common 45 47).length = 2 := by decide +kernel
theorem dE136 : cosB (45, 65) (17, 9) 36 = false ∧ cosB (45, 65) (43, -1) 45 = true ∧ (common 45 65).length = 2 := by decide +kernel
theorem dE137 : cosB (45, 70) (17, 9) 36 = true ∧ cosB (45, 70) (43, -1) 45 = false ∧ (common 45 70).length = 2 := by decide +kernel
theorem dE138 : cosB (46, 62) (17, 9) 36 = false ∧ cosB (46, 62) (43, -1) 45 = true ∧ (common 46 62).length = 2 := by decide +kernel
theorem dE139 : cosB (46, 73) (17, 9) 36 = true ∧ cosB (46, 73) (43, -1) 45 = false ∧ (common 46 73).length = 2 := by decide +kernel
theorem dE140 : cosB (47, 63) (17, 9) 36 = false ∧ cosB (47, 63) (43, -1) 45 = true ∧ (common 47 63).length = 2 := by decide +kernel
theorem dE141 : cosB (47, 72) (17, 9) 36 = true ∧ cosB (47, 72) (43, -1) 45 = false ∧ (common 47 72).length = 2 := by decide +kernel
theorem dE142 : cosB (48, 72) (17, 9) 36 = true ∧ cosB (48, 72) (43, -1) 45 = false ∧ (common 48 72).length = 2 := by decide +kernel
theorem dE143 : cosB (49, 73) (17, 9) 36 = true ∧ cosB (49, 73) (43, -1) 45 = false ∧ (common 49 73).length = 2 := by decide +kernel
theorem dE144 : cosB (50, 62) (17, 9) 36 = false ∧ cosB (50, 62) (43, -1) 45 = true ∧ (common 50 62).length = 2 := by decide +kernel
theorem dE145 : cosB (50, 64) (17, 9) 36 = false ∧ cosB (50, 64) (43, -1) 45 = true ∧ (common 50 64).length = 2 := by decide +kernel
theorem dE146 : cosB (51, 63) (17, 9) 36 = false ∧ cosB (51, 63) (43, -1) 45 = true ∧ (common 51 63).length = 2 := by decide +kernel
theorem dE147 : cosB (51, 65) (17, 9) 36 = false ∧ cosB (51, 65) (43, -1) 45 = true ∧ (common 51 65).length = 2 := by decide +kernel
theorem dE148 : cosB (52, 70) (17, 9) 36 = true ∧ cosB (52, 70) (43, -1) 45 = false ∧ (common 52 70).length = 2 := by decide +kernel
theorem dE149 : cosB (53, 71) (17, 9) 36 = true ∧ cosB (53, 71) (43, -1) 45 = false ∧ (common 53 71).length = 2 := by decide +kernel
theorem dE150 : cosB (54, 78) (17, 9) 36 = true ∧ cosB (54, 78) (43, -1) 45 = false ∧ (common 54 78).length = 2 := by decide +kernel
theorem dE151 : cosB (55, 78) (17, 9) 36 = true ∧ cosB (55, 78) (43, -1) 45 = false ∧ (common 55 78).length = 2 := by decide +kernel
theorem dE152 : cosB (56, 79) (17, 9) 36 = true ∧ cosB (56, 79) (43, -1) 45 = false ∧ (common 56 79).length = 2 := by decide +kernel
theorem dE153 : cosB (57, 79) (17, 9) 36 = true ∧ cosB (57, 79) (43, -1) 45 = false ∧ (common 57 79).length = 2 := by decide +kernel
theorem dE154 : cosB (58, 67) (17, 9) 36 = false ∧ cosB (58, 67) (43, -1) 45 = true ∧ (common 58 67).length = 2 := by decide +kernel
theorem dE155 : cosB (58, 74) (17, 9) 36 = false ∧ cosB (58, 74) (43, -1) 45 = true ∧ (common 58 74).length = 2 := by decide +kernel
theorem dE156 : cosB (58, 75) (17, 9) 36 = true ∧ cosB (58, 75) (43, -1) 45 = false ∧ (common 58 75).length = 2 := by decide +kernel
theorem dE157 : cosB (59, 66) (17, 9) 36 = false ∧ cosB (59, 66) (43, -1) 45 = true ∧ (common 59 66).length = 2 := by decide +kernel
theorem dE158 : cosB (59, 74) (17, 9) 36 = false ∧ cosB (59, 74) (43, -1) 45 = true ∧ (common 59 74).length = 2 := by decide +kernel
theorem dE159 : cosB (59, 76) (17, 9) 36 = true ∧ cosB (59, 76) (43, -1) 45 = false ∧ (common 59 76).length = 2 := by decide +kernel
theorem dE160 : cosB (60, 69) (17, 9) 36 = false ∧ cosB (60, 69) (43, -1) 45 = true ∧ (common 60 69).length = 2 := by decide +kernel
theorem dE161 : cosB (60, 75) (17, 9) 36 = true ∧ cosB (60, 75) (43, -1) 45 = false ∧ (common 60 75).length = 2 := by decide +kernel
theorem dE162 : cosB (60, 77) (17, 9) 36 = false ∧ cosB (60, 77) (43, -1) 45 = true ∧ (common 60 77).length = 2 := by decide +kernel
theorem dE163 : cosB (61, 68) (17, 9) 36 = false ∧ cosB (61, 68) (43, -1) 45 = true ∧ (common 61 68).length = 2 := by decide +kernel
theorem dE164 : cosB (61, 76) (17, 9) 36 = true ∧ cosB (61, 76) (43, -1) 45 = false ∧ (common 61 76).length = 2 := by decide +kernel
theorem dE165 : cosB (61, 77) (17, 9) 36 = false ∧ cosB (61, 77) (43, -1) 45 = true ∧ (common 61 77).length = 2 := by decide +kernel
theorem dE166 : cosB (62, 73) (17, 9) 36 = true ∧ cosB (62, 73) (43, -1) 45 = false ∧ (common 62 73).length = 2 := by decide +kernel
theorem dE167 : cosB (63, 72) (17, 9) 36 = true ∧ cosB (63, 72) (43, -1) 45 = false ∧ (common 63 72).length = 2 := by decide +kernel
theorem dE168 : cosB (64, 71) (17, 9) 36 = true ∧ cosB (64, 71) (43, -1) 45 = false ∧ (common 64 71).length = 2 := by decide +kernel
theorem dE169 : cosB (65, 70) (17, 9) 36 = true ∧ cosB (65, 70) (43, -1) 45 = false ∧ (common 65 70).length = 2 := by decide +kernel
theorem dE170 : cosB (66, 67) (17, 9) 36 = false ∧ cosB (66, 67) (43, -1) 45 = true ∧ (common 66 67).length = 2 := by decide +kernel
theorem dE171 : cosB (66, 79) (17, 9) 36 = true ∧ cosB (66, 79) (43, -1) 45 = false ∧ (common 66 79).length = 2 := by decide +kernel
theorem dE172 : cosB (67, 79) (17, 9) 36 = true ∧ cosB (67, 79) (43, -1) 45 = false ∧ (common 67 79).length = 2 := by decide +kernel
theorem dE173 : cosB (68, 69) (17, 9) 36 = false ∧ cosB (68, 69) (43, -1) 45 = true ∧ (common 68 69).length = 2 := by decide +kernel
theorem dE174 : cosB (68, 78) (17, 9) 36 = true ∧ cosB (68, 78) (43, -1) 45 = false ∧ (common 68 78).length = 2 := by decide +kernel
theorem dE175 : cosB (69, 78) (17, 9) 36 = true ∧ cosB (69, 78) (43, -1) 45 = false ∧ (common 69 78).length = 2 := by decide +kernel
theorem dE176 : cosB (74, 75) (17, 9) 36 = true ∧ cosB (74, 75) (43, -1) 45 = false ∧ (common 74 75).length = 2 := by decide +kernel
theorem dE177 : cosB (74, 76) (17, 9) 36 = true ∧ cosB (74, 76) (43, -1) 45 = false ∧ (common 74 76).length = 2 := by decide +kernel
theorem dE178 : cosB (75, 77) (17, 9) 36 = true ∧ cosB (75, 77) (43, -1) 45 = false ∧ (common 75 77).length = 2 := by decide +kernel
theorem dE179 : cosB (76, 77) (17, 9) 36 = true ∧ cosB (76, 77) (43, -1) 45 = false ∧ (common 76 77).length = 2 := by decide +kernel

def edgesC0 : List (Fin 80 × Fin 80) := [(0, 12), (0, 13), (0, 22), (0, 23), (0, 38), (0, 39), (1, 10), (1, 11), (1, 24), (1, 25)]
def edgesC1 : List (Fin 80 × Fin 80) := [(1, 40), (1, 41), (2, 3), (2, 4), (2, 18), (2, 19), (3, 5), (3, 18), (3, 20), (3, 44)]
def edgesC2 : List (Fin 80 × Fin 80) := [(3, 46), (4, 5), (4, 19), (4, 21), (4, 45), (4, 47), (5, 20), (5, 21), (6, 17), (6, 30)]
def edgesC3 : List (Fin 80 × Fin 80) := [(6, 33), (6, 56), (6, 59), (6, 66), (7, 16), (7, 31), (7, 32), (7, 57), (7, 58), (7, 67)]
def edgesC4 : List (Fin 80 × Fin 80) := [(8, 15), (8, 26), (8, 35), (8, 54), (8, 61), (8, 68), (9, 14), (9, 27), (9, 34), (9, 55)]
def edgesC5 : List (Fin 80 × Fin 80) := [(9, 60), (9, 69), (10, 11), (10, 19), (10, 70), (11, 18), (11, 71), (12, 13), (12, 21), (12, 72)]
def edgesC6 : List (Fin 80 × Fin 80) := [(13, 20), (13, 73), (14, 28), (14, 34), (14, 36), (15, 29), (15, 35), (15, 37), (16, 28), (16, 32)]
def edgesC7 : List (Fin 80 × Fin 80) := [(16, 42), (17, 29), (17, 33), (17, 43), (18, 71), (19, 70), (20, 73), (21, 72), (22, 38), (22, 48)]
def edgesC8 : List (Fin 80 × Fin 80) := [(22, 72), (23, 39), (23, 49), (23, 73), (24, 40), (24, 52), (24, 70), (25, 41), (25, 53), (25, 71)]
def edgesC9 : List (Fin 80 × Fin 80) := [(26, 37), (26, 48), (26, 54), (27, 36), (27, 49), (27, 55), (28, 36), (28, 42), (29, 37), (29, 43)]
def edgesC10 : List (Fin 80 × Fin 80) := [(30, 43), (30, 52), (30, 56), (31, 42), (31, 53), (31, 57), (32, 34), (32, 75), (33, 35), (33, 76)]
def edgesC11 : List (Fin 80 × Fin 80) := [(34, 75), (35, 76), (36, 49), (36, 50), (36, 62), (37, 48), (37, 51), (37, 63), (38, 54), (38, 78)]
def edgesC12 : List (Fin 80 × Fin 80) := [(39, 55), (39, 78), (40, 56), (40, 79), (41, 57), (41, 79), (42, 50), (42, 53), (42, 64), (43, 51)]
def edgesC13 : List (Fin 80 × Fin 80) := [(43, 52), (43, 65), (44, 46), (44, 64), (44, 71), (45, 47), (45, 65), (45, 70), (46, 62), (46, 73)]
def edgesC14 : List (Fin 80 × Fin 80) := [(47, 63), (47, 72), (48, 72), (49, 73), (50, 62), (50, 64), (51, 63), (51, 65), (52, 70), (53, 71)]
def edgesC15 : List (Fin 80 × Fin 80) := [(54, 78), (55, 78), (56, 79), (57, 79), (58, 67), (58, 74), (58, 75), (59, 66), (59, 74), (59, 76)]
def edgesC16 : List (Fin 80 × Fin 80) := [(60, 69), (60, 75), (60, 77), (61, 68), (61, 76), (61, 77), (62, 73), (63, 72), (64, 71), (65, 70)]
def edgesC17 : List (Fin 80 × Fin 80) := [(66, 67), (66, 79), (67, 79), (68, 69), (68, 78), (69, 78), (74, 75), (74, 76), (75, 77), (76, 77)]

theorem edgesL_split : edgesL = edgesC0 ++ edgesC1 ++ edgesC2 ++ edgesC3 ++ edgesC4 ++ edgesC5 ++ edgesC6 ++ edgesC7 ++ edgesC8 ++ edgesC9 ++ edgesC10 ++ edgesC11 ++ edgesC12 ++ edgesC13 ++ edgesC14 ++ edgesC15 ++ edgesC16 ++ edgesC17 := by decide +kernel

theorem dih0 : (∀ e ∈ edgesC0, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC0.filter fun e => cosB e (17, 9) 36).length = 10 ∧ (edgesC0.filter fun e => cosB e (43, -1) 45).length = 0 := by
  simp only [edgesC0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE0, dE1, dE2, dE3, dE4, dE5, dE6, dE7, dE8, dE9]

theorem dih1 : (∀ e ∈ edgesC1, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC1.filter fun e => cosB e (17, 9) 36).length = 8 ∧ (edgesC1.filter fun e => cosB e (43, -1) 45).length = 2 := by
  simp only [edgesC1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE10, dE11, dE12, dE13, dE14, dE15, dE16, dE17, dE18, dE19]

theorem dih2 : (∀ e ∈ edgesC2, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC2.filter fun e => cosB e (17, 9) 36).length = 8 ∧ (edgesC2.filter fun e => cosB e (43, -1) 45).length = 2 := by
  simp only [edgesC2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE20, dE21, dE22, dE23, dE24, dE25, dE26, dE27, dE28, dE29]

theorem dih3 : (∀ e ∈ edgesC3, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC3.filter fun e => cosB e (17, 9) 36).length = 10 ∧ (edgesC3.filter fun e => cosB e (43, -1) 45).length = 0 := by
  simp only [edgesC3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE30, dE31, dE32, dE33, dE34, dE35, dE36, dE37, dE38, dE39]

theorem dih4 : (∀ e ∈ edgesC4, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC4.filter fun e => cosB e (17, 9) 36).length = 10 ∧ (edgesC4.filter fun e => cosB e (43, -1) 45).length = 0 := by
  simp only [edgesC4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE40, dE41, dE42, dE43, dE44, dE45, dE46, dE47, dE48, dE49]

theorem dih5 : (∀ e ∈ edgesC5, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC5.filter fun e => cosB e (17, 9) 36).length = 5 ∧ (edgesC5.filter fun e => cosB e (43, -1) 45).length = 5 := by
  simp only [edgesC5, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE50, dE51, dE52, dE53, dE54, dE55, dE56, dE57, dE58, dE59]

theorem dih6 : (∀ e ∈ edgesC6, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC6.filter fun e => cosB e (17, 9) 36).length = 3 ∧ (edgesC6.filter fun e => cosB e (43, -1) 45).length = 7 := by
  simp only [edgesC6, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE60, dE61, dE62, dE63, dE64, dE65, dE66, dE67, dE68, dE69]

theorem dih7 : (∀ e ∈ edgesC7, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC7.filter fun e => cosB e (17, 9) 36).length = 6 ∧ (edgesC7.filter fun e => cosB e (43, -1) 45).length = 4 := by
  simp only [edgesC7, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE70, dE71, dE72, dE73, dE74, dE75, dE76, dE77, dE78, dE79]

theorem dih8 : (∀ e ∈ edgesC8, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC8.filter fun e => cosB e (17, 9) 36).length = 4 ∧ (edgesC8.filter fun e => cosB e (43, -1) 45).length = 6 := by
  simp only [edgesC8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE80, dE81, dE82, dE83, dE84, dE85, dE86, dE87, dE88, dE89]

theorem dih9 : (∀ e ∈ edgesC9, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC9.filter fun e => cosB e (17, 9) 36).length = 6 ∧ (edgesC9.filter fun e => cosB e (43, -1) 45).length = 4 := by
  simp only [edgesC9, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE90, dE91, dE92, dE93, dE94, dE95, dE96, dE97, dE98, dE99]

theorem dih10 : (∀ e ∈ edgesC10, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC10.filter fun e => cosB e (17, 9) 36).length = 4 ∧ (edgesC10.filter fun e => cosB e (43, -1) 45).length = 6 := by
  simp only [edgesC10, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE100, dE101, dE102, dE103, dE104, dE105, dE106, dE107, dE108, dE109]

theorem dih11 : (∀ e ∈ edgesC11, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC11.filter fun e => cosB e (17, 9) 36).length = 9 ∧ (edgesC11.filter fun e => cosB e (43, -1) 45).length = 1 := by
  simp only [edgesC11, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE110, dE111, dE112, dE113, dE114, dE115, dE116, dE117, dE118, dE119]

theorem dih12 : (∀ e ∈ edgesC12, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC12.filter fun e => cosB e (17, 9) 36).length = 7 ∧ (edgesC12.filter fun e => cosB e (43, -1) 45).length = 3 := by
  simp only [edgesC12, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE120, dE121, dE122, dE123, dE124, dE125, dE126, dE127, dE128, dE129]

theorem dih13 : (∀ e ∈ edgesC13, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC13.filter fun e => cosB e (17, 9) 36).length = 5 ∧ (edgesC13.filter fun e => cosB e (43, -1) 45).length = 5 := by
  simp only [edgesC13, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE130, dE131, dE132, dE133, dE134, dE135, dE136, dE137, dE138, dE139]

theorem dih14 : (∀ e ∈ edgesC14, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC14.filter fun e => cosB e (17, 9) 36).length = 5 ∧ (edgesC14.filter fun e => cosB e (43, -1) 45).length = 5 := by
  simp only [edgesC14, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE140, dE141, dE142, dE143, dE144, dE145, dE146, dE147, dE148, dE149]

theorem dih15 : (∀ e ∈ edgesC15, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC15.filter fun e => cosB e (17, 9) 36).length = 6 ∧ (edgesC15.filter fun e => cosB e (43, -1) 45).length = 4 := by
  simp only [edgesC15, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE150, dE151, dE152, dE153, dE154, dE155, dE156, dE157, dE158, dE159]

theorem dih16 : (∀ e ∈ edgesC16, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC16.filter fun e => cosB e (17, 9) 36).length = 6 ∧ (edgesC16.filter fun e => cosB e (43, -1) 45).length = 4 := by
  simp only [edgesC16, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE160, dE161, dE162, dE163, dE164, dE165, dE166, dE167, dE168, dE169]

theorem dih17 : (∀ e ∈ edgesC17, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edgesC17.filter fun e => cosB e (17, 9) 36).length = 8 ∧ (edgesC17.filter fun e => cosB e (43, -1) 45).length = 2 := by
  simp only [edgesC17, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false, if_true, if_false, true_or, or_true, and_true, true_and, and_self, Nat.reduceAdd, dE170, dE171, dE172, dE173, dE174, dE175, dE176, dE177, dE178, dE179]

/-- **180 edges**: pairs of corners lying together on (exactly) two face planes. -/
theorem edge_count : edges.length = 180 ∧ ∀ e ∈ edges, (common e.1 e.2).length = 2 := by
  rw [edges_eq]
  refine ⟨by decide +kernel, ?_⟩
  rw [edgesL_split]
  simp only [List.forall_mem_append, edgesC0, edgesC1, edgesC2, edgesC3, edgesC4, edgesC5, edgesC6, edgesC7, edgesC8, edgesC9, edgesC10, edgesC11, edgesC12, edgesC13, edgesC14, edgesC15, edgesC16, edgesC17, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, and_self, dE0, dE1, dE2, dE3, dE4, dE5, dE6, dE7, dE8, dE9, dE10, dE11, dE12, dE13, dE14, dE15, dE16, dE17, dE18, dE19, dE20, dE21, dE22, dE23, dE24, dE25, dE26, dE27, dE28, dE29, dE30, dE31, dE32, dE33, dE34, dE35, dE36, dE37, dE38, dE39, dE40, dE41, dE42, dE43, dE44, dE45, dE46, dE47, dE48, dE49, dE50, dE51, dE52, dE53, dE54, dE55, dE56, dE57, dE58, dE59, dE60, dE61, dE62, dE63, dE64, dE65, dE66, dE67, dE68, dE69, dE70, dE71, dE72, dE73, dE74, dE75, dE76, dE77, dE78, dE79, dE80, dE81, dE82, dE83, dE84, dE85, dE86, dE87, dE88, dE89, dE90, dE91, dE92, dE93, dE94, dE95, dE96, dE97, dE98, dE99, dE100, dE101, dE102, dE103, dE104, dE105, dE106, dE107, dE108, dE109, dE110, dE111, dE112, dE113, dE114, dE115, dE116, dE117, dE118, dE119, dE120, dE121, dE122, dE123, dE124, dE125, dE126, dE127, dE128, dE129, dE130, dE131, dE132, dE133, dE134, dE135, dE136, dE137, dE138, dE139, dE140, dE141, dE142, dE143, dE144, dE145, dE146, dE147, dE148, dE149, dE150, dE151, dE152, dE153, dE154, dE155, dE156, dE157, dE158, dE159, dE160, dE161, dE162, dE163, dE164, dE165, dE166, dE167, dE168, dE169, dE170, dE171, dE172, dE173, dE174, dE175, dE176, dE177, dE178, dE179]

/-- **Two dihedral angles**: at every edge the two face normals make an acute angle with cos² `(17 + 9φ)/36` (120
edges; dihedral ≈ 159.45°) or `(43 − φ)/45` (60 edges; ≈ 163.53°). Each edge is checked by its own lemma `dE…`; chunks of ten edges assemble them. -/
theorem dihedral : (∀ e ∈ edges, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edges.filter fun e => cosB e (17, 9) 36).length = 120 ∧ (edges.filter fun e => cosB e (43, -1) 45).length = 60 := by
  rw [edges_eq, edgesL_split]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨dih0.1, dih1.1⟩, dih2.1⟩, dih3.1⟩, dih4.1⟩, dih5.1⟩, dih6.1⟩, dih7.1⟩, dih8.1⟩, dih9.1⟩, dih10.1⟩, dih11.1⟩, dih12.1⟩, dih13.1⟩, dih14.1⟩, dih15.1⟩, dih16.1⟩, dih17.1⟩
  · simp only [List.filter_append, List.length_append, dih0.2.1, dih1.2.1, dih2.2.1, dih3.2.1, dih4.2.1, dih5.2.1, dih6.2.1, dih7.2.1, dih8.2.1, dih9.2.1, dih10.2.1, dih11.2.1, dih12.2.1, dih13.2.1, dih14.2.1, dih15.2.1, dih16.2.1, dih17.2.1] <;> norm_num
  · simp only [List.filter_append, List.length_append, dih0.2.2, dih1.2.2, dih2.2.2, dih3.2.2, dih4.2.2, dih5.2.2, dih6.2.2, dih7.2.2, dih8.2.2, dih9.2.2, dih10.2.2, dih11.2.2, dih12.2.2, dih13.2.2, dih14.2.2, dih15.2.2, dih16.2.2, dih17.2.2] <;> norm_num

/-- **Face distances**: `b²/|a|² = 228² · 9/4` (90 faces) or `228² (43 − φ)/20` (12 faces, the pentagons). -/
theorem face_dist : ∀ i, (zpMul (4, 0) (zpMul (hB i) (hB i)) = zpMul (467856, 0) (zvDot (hA i) (hA i)) ∧ nOn i ≠ 5) ∨
    (zpMul (20, 0) (zpMul (hB i) (hB i)) = zpMul (zpMul (51984, 0) (43, -1)) (zvDot (hA i) (hA i)) ∧ nOn i = 5) := by
  decide +kernel

def opp (i : Fin 102) : Fin 102 := if i = (0 : Fin 102) then (32 : Fin 102) else (101 : Fin 102)
/-- Faces `i0`, `i1` have opposite faces (central symmetry). -/
theorem opp_ok : ∀ i ∈ [(0 : Fin 102), (60 : Fin 102)], hA (opp i) = zvNeg (hA i) ∧ hB (opp i) = hB i := by decide +kernel

theorem norm_pos : ∀ i, zpPos (zvDot (hA i) (hA i)) = true := by decide +kernel

/-- **No insphere**: no point is at one distance from all 102 face planes. -/
theorem no_insphere : ¬ ∃ (x : Fin 3 → ℝ) (r : ℝ), ∀ i,
    ev (hB i) - fLin (hA i) x = r * Real.sqrt (ev (zvDot (hA i) (hA i))) := by
  rintro ⟨x, r, hx⟩
  have key : ∀ i ∈ [(0 : Fin 102), (60 : Fin 102)], ev (hB i) = r * Real.sqrt (ev (zvDot (hA i) (hA i))) := by
    intro i hi
    have h1 := hx i
    have h2 := hx (opp i)
    rw [(opp_ok i hi).1, (opp_ok i hi).2, fLin_neg] at h2
    have e : zvDot (zvNeg (hA i)) (zvNeg (hA i)) = zvDot (hA i) (hA i) := by
      simp only [zvDot, zvNeg, zpMul, zpAdd, zpNeg]; ext <;> ring
    rw [e] at h2
    linarith
  have sq : ∀ i ∈ [(0 : Fin 102), (60 : Fin 102)], ev (hB i) * ev (hB i) = r * r * ev (zvDot (hA i) (hA i)) := by
    intro i hi
    have hn : 0 ≤ ev (zvDot (hA i) (hA i)) := le_of_lt (ev_pos (norm_pos i))
    rw [key i hi, show r * Real.sqrt (ev (zvDot (hA i) (hA i))) * (r * Real.sqrt (ev (zvDot (hA i) (hA i)))) =
      r * r * (Real.sqrt (ev (zvDot (hA i) (hA i))) * Real.sqrt (ev (zvDot (hA i) (hA i)))) by ring,
      Real.mul_self_sqrt hn]
  have a0 := sq (0 : Fin 102) (by simp)
  have a1 := sq (60 : Fin 102) (by simp)
  have t0 : zpMul (4, 0) (zpMul (hB (0 : Fin 102)) (hB (0 : Fin 102))) = zpMul (467856, 0) (zvDot (hA (0 : Fin 102)) (hA (0 : Fin 102))) := by decide +kernel
  have t1 : zpMul (20, 0) (zpMul (hB (60 : Fin 102)) (hB (60 : Fin 102))) =
      zpMul (zpMul (51984, 0) (43, -1)) (zvDot (hA (60 : Fin 102)) (hA (60 : Fin 102))) := by decide +kernel
  have p0 := ev_pos (norm_pos (0 : Fin 102))
  have e0 : 4 * (ev (hB (0 : Fin 102)) * ev (hB (0 : Fin 102))) = 467856 * ev (zvDot (hA (0 : Fin 102)) (hA (0 : Fin 102))) := by
    have := congrArg ev t0
    simp only [ev_mul] at this
    rwa [show ev (4, 0) = 4 by simp [ev], show ev (467856, 0) = 467856 by simp [ev]] at this
  have e1 : 20 * (ev (hB (60 : Fin 102)) * ev (hB (60 : Fin 102))) = 51984 * (43 - gold) * ev (zvDot (hA (60 : Fin 102)) (hA (60 : Fin 102))) := by
    have := congrArg ev t1
    simp only [ev_mul] at this
    rwa [show ev (20, 0) = 20 by simp [ev], show ev (51984, 0) = 51984 by simp [ev],
      show ev (43, -1) = 43 - gold by simp [ev]; ring] at this
  have p1 := ev_pos (norm_pos (60 : Fin 102))
  rw [a0] at e0
  rw [a1] at e1
  have r0 : r * r = 116964 := by
    have : (4 * (r * r) - 467856) * ev (zvDot (hA (0 : Fin 102)) (hA (0 : Fin 102))) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have r1 : (20 * (r * r) - 51984 * (43 - gold)) * ev (zvDot (hA (60 : Fin 102)) (hA (60 : Fin 102))) = 0 := by linarith
  rcases mul_eq_zero.1 r1 with h | h
  · rw [r0] at h; linarith [one_lt_gold]
  · linarith

def ps : Fin 102 → Bool := ![true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, false, true, true, false, false, true, true, true, true, false, true, true, false, true, false, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, false]
def pj : Fin 102 → Fin 90 := ![14, 15, 16, 19, 20, 21, 57, 80, 29, 31, 32, 33, 64, 63, 2, 81, 61, 77, 0, 35, 41, 54, 4, 3, 69, 84, 83, 66, 59, 28, 86, 85, 74, 71, 25, 34, 36, 7, 8, 22, 11, 12, 75, 89, 43, 45, 39, 44, 55, 52, 49, 50, 82, 58, 23, 10, 73, 87, 26, 17, 0, 78, 40, 0, 1, 67, 60, 27, 13, 37, 46, 0, 6, 65, 0, 0, 68, 30, 72, 79, 0, 53, 47, 0, 9, 0, 24, 88, 42, 38, 0, 51, 48, 0, 5, 70, 56, 62, 76, 0, 18, 0]
def pt : Fin 102 → Fin 32 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 4, 5, 0, 0, 0, 0, 13, 0, 0, 8, 0, 15, 0, 0, 0, 0, 27, 0, 0, 11, 0, 0, 0, 0, 0, 31, 0, 23]
def pk : Fin 102 → ZP × ℕ := ![((11, -6), 1), ((5, -1), 3), ((5, -1), 3), ((11, -6), 1), ((5, -1), 3), ((11, -6), 1), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((11, -6), 1), ((1, 0), 1), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((1, 0), 1), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((11, -6), 1), ((5, -1), 3), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((5, -1), 3), ((11, -6), 1), ((5, -1), 3), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((5, -1), 3), ((1, 0), 1), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((5, -1), 3), ((5, -1), 3), ((11, -6), 1), ((11, -6), 1), ((5, -1), 3), ((11, -6), 1), ((5, -1), 3), ((5, -1), 3), ((5, -1), 3), ((1, 0), 1), ((11, -6), 1), ((1, 0), 1), ((11, -6), 1), ((5, -1), 3), ((5, -1), 3), ((5, -1), 3), ((1, 0), 1), ((5, -1), 3), ((5, -1), 3), ((11, -6), 1), ((5, -1), 3), ((5, -1), 3), ((5, -1), 3), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1), ((1, 0), 1)]

/-- **Face planes**: each face plane of `H` is a face plane of `jtI` (the 90 touching faces) or of `TI` (the 12
pentagons). -/
theorem planes_jti_ti : coverB jtiA jtiB tiA tiB hA hB ps pj pt pk = true ∧
    ((List.finRange 102).filter fun i => ps i).length = 90 := by
  constructor <;> decide +kernel

/-- **Volume** in the paper's units: `(189√5 − 365)/4` ≈ 14.4042. -/
theorem volume_unit : volume ((1 / 228 : ℝ) • sol (nR hA) (bR hB)) =
    ENNReal.ofReal ((189 * Real.sqrt 5 - 365) / 4) := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, VolH.volume_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by norm_num)]
  simp only [ev, gold]; push_cast; ring

end Grp7.Rec016
