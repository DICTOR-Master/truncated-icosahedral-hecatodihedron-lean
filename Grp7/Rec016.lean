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

/-- The listed corners of each face lie on its plane, and they are all the corners on it. -/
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

theorem inc_ok : ∀ j i, i ∈ inc j ↔ zvDot (hA i) (hP j) = hB i := by decide +kernel

def common (j k : Fin 80) : List (Fin 102) := (inc j).filter fun i => decide (i ∈ inc k)
def edges : List (Fin 80 × Fin 80) :=
  ((List.finRange 80).flatMap fun j => (List.finRange 80).map fun k => (j, k)).filter
    fun e => decide (e.1 < e.2) && decide (2 ≤ (common e.1 e.2).length)

/-- **180 edges**: pairs of corners lying together on (exactly) two face planes. -/
theorem edge_count : edges.length = 180 ∧ ∀ e ∈ edges, (common e.1 e.2).length = 2 := by
  constructor <;> decide +kernel

def cosB (e : Fin 80 × Fin 80) (v : ZP) (d : ℕ) : Bool :=
  let f := (common e.1 e.2).getD 0 0; let g := (common e.1 e.2).getD 1 0
  let c := zvDot (hA f) (hA g)
  zpPos c && decide (zpMul ((d : ℤ), 0) (zpMul c c) = zpMul v (zpMul (zvDot (hA f) (hA f)) (zvDot (hA g) (hA g))))

/-- **Two dihedral angles**: at every edge the two face normals make an acute angle with cos² `(17 + 9φ)/36` (120
edges; dihedral ≈ 159.45°) or `(43 − φ)/45` (60 edges; ≈ 163.53°). -/
theorem dihedral : (∀ e ∈ edges, cosB e (17, 9) 36 = true ∨ cosB e (43, -1) 45 = true) ∧
    (edges.filter fun e => cosB e (17, 9) 36).length = 120 ∧ (edges.filter fun e => cosB e (43, -1) 45).length = 60 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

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
