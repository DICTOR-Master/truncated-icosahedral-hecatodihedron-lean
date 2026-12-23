module

public import Grp7.Tools
public import DictoNesting.Cycle.Steps

@[expose] public section

/-!
# Record 009 (The DICTO Hecatogdoecontahedron): the compound of `H` and its polar, in Lean

Frame: the golden cycle's (`DictoNesting.Cycle`, corners × 228). The Dharma's truncated icosahedron `TI` (`tiP`) has its
90 edge midpoints on the sphere `|x|² = 342²` (`r2`; 342 = 228 · 3/2, the paper's squared radius 9/4). `O` is the polar of
`H` in that sphere: the solid `x · p ≤ r2` over the corners `p` of `H` (`polO`). Proved: its corners are the points
`r2 a / b` of `H`'s face planes `a · x ≤ b` (`qc`, `polO_eq`), i.e. `(6 − 3φ) = 3/φ²` times the cycle's `O`
(`qc_eq_o`); its 90 corners on the sphere are exactly the 90 edge midpoints of `TI` (`o_mid`); no corner of `H` lies in
`O` (`h_out_o`), no corner of `O` lies in the interior of `H` (`o_not_int_h`: 90 lie on `H`'s faces, 12 outside);
the sphere touches exactly the 90 faces of `H` with 3 or 4 corners (triangles, rhombi) and cuts the 12 with five
(`face_kinds`); the common core `H ∩ O` is the rectified truncated icosahedron `rTI` (`core_eq`), whose corners are the
`TI` edge midpoints (`rti_mid`); the hull of both is the joined truncated icosahedron `jtI` (`hull_eq`).

With Claude (Anthropic).
-/

namespace Grp7.Rec009

open Set DictoHeptahedraProof DictoNesting
open scoped Pointwise

/-- The squared midsphere radius `342²` (frame 228; `9/4` in the paper's units). -/
def r2 : ZP := (116964, 0)

/-- The polar `O` of `H` in the sphere `|x|² = r2`. -/
def polO : Set (Fin 3 → ℝ) := faceSolid hP (fun _ => r2)

/-- The polar corners `r2 a / b` of `H`'s face planes, in `H`'s face order. -/
def qc : Fin 102 → ZV := ![((-171, -57), (-171, 228), (0, -57)), ((-228, -57), (-171, 171), (-57, 0)), ((-228, -57), (-171, 171), (57, 0)), ((-171, 171), (-57, 0), (-228, -57)), ((-171, 228), (0, 57), (-171, -57)), ((-171, 171), (57, 0), (-228, -57)), ((-171, -57), (-171, 228), (0, 57)), ((57, 0), (228, 57), (171, -171)), ((171, 57), (-171, 228), (0, 57)), ((228, 57), (-171, 171), (57, 0)), ((-57, 0), (-228, -57), (171, -171)), ((0, -57), (-171, -57), (171, -228)), ((-114, 228), (0, 0), (-228, 0)), ((-171, 228), (0, -57), (-171, -57)), ((114, -228), (0, 0), (228, 0)), ((0, -57), (171, 57), (171, -228)), ((228, 57), (-171, 171), (-57, 0)), ((171, -171), (-57, 0), (228, 57)), ((171, -228), (0, -57), (171, 57)), ((0, 0), (-228, 0), (114, -228)), ((-171, -57), (171, -228), (0, 57)), ((171, -228), (0, -57), (-171, -57)), ((171, -171), (57, 0), (228, 57)), ((171, -228), (0, 57), (171, 57)), ((57, 0), (228, 57), (-171, 171)), ((0, 57), (171, 57), (171, -228)), ((0, 0), (228, 0), (114, -228)), ((228, 0), (-114, 228), (0, 0)), ((171, 57), (-171, 228), (0, -57)), ((-114, 228), (0, 0), (228, 0)), ((-171, 171), (-57, 0), (228, 57)), ((-171, 228), (0, -57), (171, 57)), ((171, 57), (171, -228), (0, 57)), ((-57, 0), (-228, -57), (-171, 171)), ((0, -57), (-171, -57), (-171, 228)), ((57, 0), (-228, -57), (171, -171)), ((0, 57), (-171, -57), (171, -228)), ((0, 57), (171, 57), (-171, 228)), ((0, 0), (228, 0), (-114, 228)), ((0, -57), (171, 57), (-171, 228)), ((-171, 171), (57, 0), (228, 57)), ((-171, 228), (0, 57), (171, 57)), ((228, 0), (114, -228), (0, 0)), ((0, 0), (-228, 0), (-114, 228)), ((-228, -57), (171, -171), (57, 0)), ((-228, -57), (171, -171), (-57, 0)), ((-228, 0), (114, -228), (0, 0)), ((-171, -57), (171, -228), (0, -57)), ((114, -228), (0, 0), (-228, 0)), ((171, -228), (0, 57), (-171, -57)), ((171, -171), (-57, 0), (-228, -57)), ((171, -171), (57, 0), (-228, -57)), ((-57, 0), (228, 57), (171, -171)), ((-228, 0), (-114, 228), (0, 0)), ((-57, 0), (228, 57), (-171, 171)), ((171, 57), (171, -228), (0, -57)), ((57, 0), (-228, -57), (-171, 171)), ((0, 57), (-171, -57), (-171, 228)), ((228, 57), (171, -171), (57, 0)), ((228, 57), (171, -171), (-57, 0)), ((-216, -54), (-162, 216), (0, 0)), ((0, 0), (0, 0), (342, 0)), ((0, -171), (171, -171), (171, 0)), ((-162, 216), (0, 0), (-216, -54)), ((0, -171), (-171, 171), (171, 0)), ((171, 0), (0, 171), (-171, 171)), ((0, 171), (-171, 171), (-171, 0)), ((0, 171), (171, -171), (171, 0)), ((-171, 171), (-171, 0), (0, -171)), ((-171, 0), (0, -171), (-171, 171)), ((171, -171), (-171, 0), (0, -171)), ((162, -216), (0, 0), (216, 54)), ((171, -171), (171, 0), (0, 171)), ((-171, 171), (171, 0), (0, -171)), ((0, 0), (216, 54), (162, -216)), ((216, 54), (-162, 216), (0, 0)), ((171, 0), (0, 171), (171, -171)), ((0, 171), (-171, 171), (171, 0)), ((0, 0), (-342, 0), (0, 0)), ((171, -171), (-171, 0), (0, 171)), ((0, 0), (-216, -54), (162, -216)), ((0, -171), (171, -171), (-171, 0)), ((171, -171), (171, 0), (0, -171)), ((0, 0), (216, 54), (-162, 216)), ((-171, 171), (171, 0), (0, 171)), ((-162, 216), (0, 0), (216, 54)), ((171, 0), (0, -171), (171, -171)), ((-171, 171), (-171, 0), (0, 171)), ((-342, 0), (0, 0), (0, 0)), ((-171, 0), (0, -171), (171, -171)), ((-216, -54), (162, -216), (0, 0)), ((0, -171), (-171, 171), (-171, 0)), ((0, 0), (0, 0), (-342, 0)), ((162, -216), (0, 0), (-216, -54)), ((-171, 0), (0, 171), (171, -171)), ((0, 0), (342, 0), (0, 0)), ((-171, 0), (0, 171), (-171, 171)), ((0, 171), (171, -171), (-171, 0)), ((171, 0), (0, -171), (-171, 171)), ((0, 0), (-216, -54), (-162, 216)), ((342, 0), (0, 0), (0, 0)), ((216, 54), (162, -216), (0, 0))]

/-- `qc i` is the pole of face plane `i` of `H`: `b · qc = r2 · a`. -/
theorem qc_polar : ∀ i, zvSmul (hB i) (qc i) = zvSmul r2 (hA i) := by decide +kernel

/-- The compound partner is `(6 − 3φ)` times the cycle's `O` (the same 102 corners). -/
theorem qc_eq_o : cornersInB qc (fun j => zvSmul (6, -3) (oP j)) = true ∧
    cornersInB (fun j => zvSmul (6, -3) (oP j)) qc = true := by
  constructor <;> decide +kernel

lemma cornerSolid_smul (c : ZP) {n : ℕ} (p : Fin n → ZV) :
    cornerSolid (fun j => zvSmul c (p j)) = ev c • cornerSolid p := by
  simp only [cornerSolid, evV_smul]
  rw [← convexHull_smul, ← Set.image_smul, ← Set.range_comp]; rfl

lemma faceSolid_zsmul {m : ℕ} (a : Fin m → ZV) (b : Fin m → ZP) (c : ZP) (hc : zpPos c = true) :
    faceSolid a (fun i => zpMul c (b i)) = ev c • faceSolid a b := by
  rw [faceSolid_smul (ev_pos hc)]; ext x; simp [faceSolid, ev_mul]

def o_i : Fin 80 → Fin 80 := ![20, 26, 28, 14, 44, 64, 42, 46, 73, 23, 50, 62, 36, 49, 5, 3, 2, 29, 54, 37, 63, 27, 9, 60, 39, 55, 78, 69, 77, 16, 74, 75, 34, 32, 71, 18, 47, 4, 51, 11, 21, 13, 12, 0, 38, 72, 22, 48, 76, 15, 35, 8, 68, 61, 31, 57, 53, 19, 79, 56, 40, 17, 33, 6, 66, 59, 7, 58, 67, 41, 25, 45, 65, 43, 30, 52, 70, 1, 10, 24]
def o_k : Fin 80 → ZP × ℕ := ![((17, 28), 3), ((6, 11), 1), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((17, 28), 3), ((19, 38), 3), ((19, 38), 3), ((19, 38), 3), ((19, 38), 3), ((17, 28), 3), ((6, 11), 1), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((19, 38), 3), ((19, 38), 3), ((19, 38), 3), ((17, 28), 3), ((19, 38), 3), ((6, 11), 1), ((6, 11), 1), ((19, 38), 3), ((6, 11), 1), ((6, 11), 1), ((17, 28), 3), ((19, 38), 3), ((19, 38), 3), ((17, 28), 3), ((6, 11), 1), ((17, 28), 3), ((19, 38), 3), ((17, 28), 3), ((17, 28), 3), ((19, 38), 3), ((17, 28), 3), ((19, 38), 3), ((19, 38), 3), ((17, 28), 3), ((17, 28), 3), ((17, 28), 3), ((17, 28), 3), ((17, 28), 3), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((6, 11), 1), ((17, 28), 3), ((19, 38), 3), ((19, 38), 3), ((6, 11), 1), ((6, 11), 1), ((17, 28), 3), ((19, 38), 3), ((17, 28), 3), ((19, 38), 3), ((17, 28), 3), ((6, 11), 1), ((6, 11), 1), ((17, 28), 3), ((19, 38), 3), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((19, 38), 3), ((17, 28), 3), ((19, 38), 3), ((6, 11), 1), ((19, 38), 3), ((19, 38), 3), ((19, 38), 3), ((17, 28), 3), ((19, 38), 3)]
/-- **`O` is the solid of the corners `qc`.** -/
theorem polO_eq : polO = cornerSolid qc := by
  apply le_antisymm
  · have h1 : polO ⊆ faceSolid oA (fun i => zpMul (6, -3) (oB i)) := by
      intro x hx
      exact inter_subset_of_cover (a2 := hP) (b2 := fun _ => r2) (s := fun _ => true) (i2 := fun _ => (0 : Fin 80)) (i1 := o_i) (κ := o_k)
        (by decide +kernel) ⟨hx, hx⟩
    rw [faceSolid_zsmul _ _ _ (by decide), o_two, ← cornerSolid_smul] at h1
    exact h1.trans (cornerSolid_mono qc_eq_o.1)
  · exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- The 90 edges of `TI` (pairs of corners at the least distance). -/
def e1 : Fin 90 → Fin 60 := ![0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 27, 28, 28, 29, 30, 30, 31, 32, 32, 33, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 43, 44, 45, 46, 46, 47, 47, 48, 48, 49, 49, 54, 56, 58]
def e2 : Fin 90 → Fin 60 := ![1, 10, 11, 12, 13, 3, 11, 16, 10, 17, 5, 13, 14, 12, 15, 19, 20, 26, 18, 21, 27, 20, 23, 24, 21, 22, 25, 32, 33, 34, 35, 28, 36, 29, 37, 30, 40, 31, 41, 36, 42, 37, 43, 38, 39, 40, 44, 41, 45, 26, 46, 27, 47, 48, 49, 29, 42, 43, 31, 44, 45, 34, 52, 35, 53, 50, 51, 51, 50, 50, 52, 51, 53, 53, 52, 56, 57, 54, 55, 55, 58, 54, 58, 57, 59, 56, 59, 55, 57, 59]
/-- `TI`'s squared edge length in this frame. -/
def tiE : ZP := (103968, -51984)

def d2 (u v : ZV) : ZP := zvDot (zvSub u v) (zvSub u v)

/-- **The edges of `TI`**: the 90 listed pairs are at distance² `tiE`, no two corners are nearer, and every pair at that
distance is listed. -/
theorem ti_edges : (∀ e, d2 (tiP (e1 e)) (tiP (e2 e)) = tiE) ∧
    (∀ i j, i ≠ j → zpNonneg (zpSub (d2 (tiP i) (tiP j)) tiE) = true) ∧
    (∀ i j, i < j → d2 (tiP i) (tiP j) = tiE → ∃ e, e1 e = i ∧ e2 e = j) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The 90 corners of `O` on the sphere are exactly the 90 edge midpoints of `TI`**; its other 12 corners are off it. -/
theorem o_mid : (∀ e, ∃ i, zvSmul (2, 0) (qc i) = zvAdd (tiP (e1 e)) (tiP (e2 e)) ∧ zvDot (qc i) (qc i) = r2) ∧
    (∀ i, zvDot (qc i) (qc i) = r2 → ∃ e, zvSmul (2, 0) (qc i) = zvAdd (tiP (e1 e)) (tiP (e2 e))) ∧
    ((List.finRange 102).filter fun i => decide (zvDot (qc i) (qc i) = r2)).length = 90 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The core's corners**: the corners of `rTI` are exactly the edge midpoints of `TI`, all on the sphere. -/
theorem rti_mid : (∀ e, ∃ k, zvSmul (2, 0) (rtiP k) = zvAdd (tiP (e1 e)) (tiP (e2 e))) ∧
    (∀ k, ∃ e, zvSmul (2, 0) (rtiP k) = zvAdd (tiP (e1 e)) (tiP (e2 e))) ∧ (∀ k, zvDot (rtiP k) (rtiP k) = r2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **No corner of `H` lies in `O`**: each is strictly outside the polar plane of itself. -/
theorem h_out_o : ∀ k, evV (hP k) ∉ polO := by
  have h : ∀ k, zpPos (zpSub (zvDot (hP k) (hP k)) r2) = true := by decide +kernel
  intro k hk
  have := hk k
  have hp := ev_pos (h k)
  rw [ev_sub, ← fLin_evV] at hp
  linarith

/-- **No corner of `O` lies in the interior of `H`**: each meets or crosses a face plane of `H`. -/
theorem o_not_int_h : ∀ i, ∃ k, zpNonneg (zpSub (zvDot (hA k) (qc i)) (hB k)) = true := by decide +kernel

def nOn (i : Fin 102) : ℕ := ((List.finRange 80).filter fun j => decide (zvDot (hA i) (hP j) = hB i)).length

/-- **The midsphere and the faces of `H`**: the 90 faces with three or four corners touch the sphere, at their pole
`qc i`, which lies in `H` on that face; the 12 faces with five corners are nearer the centre (the sphere cuts them).
The 12 corresponding corners of `O` lie outside `H`. -/
theorem face_kinds : ∀ i,
    ((nOn i = 3 ∨ nOn i = 4) ∧ zpMul (hB i) (hB i) = zpMul r2 (zvDot (hA i) (hA i)) ∧
        insideB hA hB ![qc i] = true ∧ zvDot (hA i) (qc i) = hB i) ∨
    (nOn i = 5 ∧ zpPos (zpSub (zpMul r2 (zvDot (hA i) (hA i))) (zpMul (hB i) (hB i))) = true ∧
        zpPos (zpSub (zvDot (hA i) (qc i)) (hB i)) = true) := by
  decide +kernel

/-- Counts: 30 + 60 touching faces (4 and 3 corners), 12 cut (5 corners). -/
theorem face_counts : ((List.finRange 102).filter fun i => decide (nOn i = 3)).length = 60 ∧
    ((List.finRange 102).filter fun i => decide (nOn i = 4)).length = 30 ∧
    ((List.finRange 102).filter fun i => decide (nOn i = 5)).length = 12 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def cs : Fin 92 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, true, true, false, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false]
def ci1 : Fin 92 → Fin 102 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 80, 0, 0, 0, 101, 63, 0, 74, 85, 0, 0, 0, 93, 0, 83, 0, 99, 0, 0, 75, 0, 0, 60, 0, 71, 0]
def ci2 : Fin 92 → Fin 80 := ![14, 28, 13, 5, 20, 23, 49, 27, 29, 15, 77, 69, 60, 34, 17, 63, 48, 47, 21, 50, 62, 46, 39, 55, 2, 30, 26, 68, 61, 16, 32, 31, 53, 57, 41, 35, 33, 74, 12, 22, 44, 64, 45, 56, 19, 40, 25, 38, 54, 58, 67, 66, 59, 52, 10, 24, 18, 11, 51, 65, 0, 36, 9, 75, 37, 73, 0, 3, 4, 8, 0, 0, 42, 0, 0, 76, 0, 72, 0, 79, 0, 78, 0, 7, 6, 0, 70, 1, 0, 71, 0, 43]
def ck : Fin 92 → ZP × ℕ := ![((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((1, 1), 4), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((0, 1), 4), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((0, 1), 4), ((1, 1), 4), ((-57, 57), 1), ((0, 1), 4), ((1, 1), 4), ((-57, 57), 1), ((-57, 57), 1), ((-57, 57), 1), ((0, 1), 4), ((-57, 57), 1), ((0, 1), 4), ((-57, 57), 1), ((0, 1), 4), ((-57, 57), 1), ((-57, 57), 1), ((0, 1), 4), ((-57, 57), 1), ((-57, 57), 1), ((1, 1), 4), ((-57, 57), 1), ((0, 1), 4), ((-57, 57), 1)]

/-- **The common core `H ∩ O` is the rectified truncated icosahedron `rTI`.** -/
theorem core_eq : faceSolid hA hB ∩ polO = cornerSolid rtiP := by
  apply le_antisymm
  · rw [← rti_two]
    exact inter_subset_of_cover (s := cs) (i1 := ci1) (i2 := ci2) (κ := ck) (by decide +kernel)
  · exact subset_inter (cornerSolid_subset_faceSolid (by decide +kernel))
      (cornerSolid_subset_faceSolid (by decide +kernel))

/-- **The hull of `H` and `O` together is the joined truncated icosahedron `jtI`** (combinatorially the rhombic enneacontahedron). -/
theorem hull_eq : cornerSolid (Fin.append hP qc) = cornerSolid jtiP :=
  cornerSolid_eq_of (by decide +kernel) jti_two (by decide +kernel)

end Grp7.Rec009
