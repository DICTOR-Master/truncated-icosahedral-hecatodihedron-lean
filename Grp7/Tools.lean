module

public import DictoNesting.Basic

@[expose] public section

/-!
# Group 7 tools: scaled solids, matched face planes, least scales

Small general lemmas on the `ℤ[φ]` solids of `DictoNesting.Basic` (`faceSolid`, `cornerSolid`): a face plane that is a
positive multiple of another bounds the same half-space; a solid all of whose face planes are among the planes of two
others contains their common part; scaling a solid; and the **least scale** lemma: if every corner of `P` lies in
`s · Q` and one corner lies on a face plane of `s · Q`, then `s` is the least such scale.

With Claude (Anthropic).
-/

namespace Grp7

open Set DictoHeptahedraProof DictoNesting
open scoped Pointwise

variable {m n : ℕ}

lemma fLin_smul (c : ZP) (u : ZV) (x : Fin 3 → ℝ) : fLin (zvSmul c u) x = ev c * fLin u x := by
  simp [fLin, zvSmul]; ring

/-- Plane `(a', b')` is plane `(a, b)` times `κ / d` (`κ > 0`, `d > 0`). -/
def scaledB (a : ZV) (b : ZP) (κ : ZP × ℕ) (a' : ZV) (b' : ZP) : Bool :=
  zpPos κ.1 && decide (0 < κ.2) && decide (zvSmul ((κ.2 : ℤ), 0) a' = zvSmul κ.1 a) &&
    decide (zpMul ((κ.2 : ℤ), 0) b' = zpMul κ.1 b)

lemma half_of_scaled {a a' : ZV} {b b' : ZP} {κ : ZP × ℕ} (h : scaledB a b κ a' b' = true)
    {x : Fin 3 → ℝ} (hx : fLin a x ≤ ev b) : fLin a' x ≤ ev b' := by
  simp only [scaledB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hd⟩, ha⟩, hb⟩ := h
  have hp := ev_pos hk
  have hD : ev ((κ.2 : ℤ), 0) = (κ.2 : ℝ) := by simp [ev]
  have hd' : (0 : ℝ) < κ.2 := by exact_mod_cast hd
  have e1 := congrArg (fun u => fLin u x) ha
  simp only [fLin_smul, hD] at e1
  have e2 := congrArg ev hb
  rw [ev_mul, ev_mul, hD] at e2
  have : (κ.2 : ℝ) * fLin a' x ≤ (κ.2 : ℝ) * ev b' := by
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hx hp.le
  exact le_of_mul_le_mul_left this hd'

/-- Every face plane of `(a', b')` is a positive multiple of a face plane of `(a1, b1)` (`s k = true`) or of
`(a2, b2)` (`s k = false`). -/
def coverB {m1 m2 : ℕ} (a1 : Fin m1 → ZV) (b1 : Fin m1 → ZP) (a2 : Fin m2 → ZV) (b2 : Fin m2 → ZP)
    (a' : Fin m → ZV) (b' : Fin m → ZP) (s : Fin m → Bool) (i1 : Fin m → Fin m1) (i2 : Fin m → Fin m2)
    (κ : Fin m → ZP × ℕ) : Bool :=
  (List.finRange m).all fun k =>
    if s k then scaledB (a1 (i1 k)) (b1 (i1 k)) (κ k) (a' k) (b' k)
    else scaledB (a2 (i2 k)) (b2 (i2 k)) (κ k) (a' k) (b' k)

/-- **The common part of two solids lies in a solid whose face planes are all among theirs.** -/
theorem inter_subset_of_cover {m1 m2 : ℕ} {a1 : Fin m1 → ZV} {b1 : Fin m1 → ZP} {a2 : Fin m2 → ZV}
    {b2 : Fin m2 → ZP} {a' : Fin m → ZV} {b' : Fin m → ZP} {s : Fin m → Bool} {i1 : Fin m → Fin m1}
    {i2 : Fin m → Fin m2} {κ : Fin m → ZP × ℕ} (h : coverB a1 b1 a2 b2 a' b' s i1 i2 κ = true) :
    faceSolid a1 b1 ∩ faceSolid a2 b2 ⊆ faceSolid a' b' := by
  rintro x ⟨h1, h2⟩ k
  simp only [coverB, List.all_eq_true, List.mem_finRange, forall_const] at h
  have hk := h k
  cases hs : s k
  · rw [hs] at hk; exact half_of_scaled (by simpa using hk) (h2 _)
  · rw [hs] at hk; exact half_of_scaled (by simpa using hk) (h1 _)

/-- Every corner of `q` is a corner of `p`. -/
def cornersInB (p : Fin n → ZV) (q : Fin m → ZV) : Bool :=
  (List.finRange m).all fun k => (List.finRange n).any fun j => decide (p j = q k)

theorem cornerSolid_mono {p : Fin n → ZV} {q : Fin m → ZV} (h : cornersInB p q = true) :
    cornerSolid q ⊆ cornerSolid p := by
  refine convexHull_mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [cornersInB, List.all_eq_true, List.mem_finRange, forall_const, List.any_eq_true, true_and,
    decide_eq_true_eq] at h
  obtain ⟨j, hj⟩ := h k
  exact ⟨j, by simp only [hj]⟩

/-- **A solid given by corners equals one given by planes**, when its corners satisfy the planes and the planes'
solid is the hull of corners all among them. -/
theorem cornerSolid_eq_of {p : Fin n → ZV} {a : Fin m → ZV} {b : Fin m → ZP} {n' : ℕ} {r : Fin n' → ZV}
    (hin : insideB a b p = true) (htwo : faceSolid a b = cornerSolid r) (hc : cornersInB p r = true) :
    cornerSolid p = cornerSolid r := by
  apply le_antisymm
  · rw [← htwo]; exact cornerSolid_subset_faceSolid hin
  · exact cornerSolid_mono hc

lemma faceSolid_smul {a : Fin m → ZV} {b : Fin m → ZP} {c : ℝ} (hc : 0 < c) :
    c • faceSolid a b = {x | ∀ i, fLin (a i) x ≤ c * ev (b i)} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [faceSolid, Set.mem_ofPred_eq, map_smul, smul_eq_mul]
  constructor
  · intro h i; have := h i; rw [inv_mul_le_iff₀ hc] at this; exact this
  · intro h i; rw [inv_mul_le_iff₀ hc]; exact h i

/-- **Least scale.** If every face bound `b i` is positive (the centre is inside), every corner of `p` satisfies
`a i · x ≤ s b i` (`s = ev sn / sd`) and corner `j0` lies on plane `i0`, then `s` is the least positive scale `c` with
`cornerSolid p ⊆ c • faceSolid a b`. -/
theorem least_scale {a : Fin m → ZV} {b : Fin m → ZP} {p : Fin n → ZV} (sn : ZP) (sd : ℕ) (hsd : 0 < sd)
    (hpos : ∀ i, zpPos (b i) = true)
    (hin : insideB a (fun i => zpMul sn (b i)) (fun j => zvSmul ((sd : ℤ), 0) (p j)) = true)
    (i0 : Fin m) (j0 : Fin n)
    (hon : zvDot (a i0) (zvSmul ((sd : ℤ), 0) (p j0)) = zpMul sn (b i0))
    {c : ℝ} (hc : 0 < c) : cornerSolid p ⊆ c • faceSolid a b ↔ ev sn / sd ≤ c := by
  have hD : ev ((sd : ℤ), 0) = (sd : ℝ) := by simp [ev]
  have hsd' : (0 : ℝ) < sd := by exact_mod_cast hsd
  rw [faceSolid_smul hc]
  constructor
  · intro h
    have hj := h (subset_convexHull ℝ _ ⟨j0, rfl⟩) i0
    have e := congrArg ev hon
    rw [← fLin_evV, evV_smul, map_smul, hD, ev_mul, smul_eq_mul] at e
    have hb := ev_pos (hpos i0)
    rw [div_le_iff₀ hsd']
    have : ev sn * ev (b i0) ≤ (c * sd) * ev (b i0) := by nlinarith
    exact le_of_mul_le_mul_right this hb
  · intro hle
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩ i
      have h1 := corner_mem_faceSolid hin j i
      simp only [evV_smul, map_smul, hD, ev_mul, smul_eq_mul] at h1
      have hb := (ev_pos (hpos i)).le
      have : fLin (a i) (evV (p j)) ≤ ev sn / sd * ev (b i) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsd']; linarith
      exact this.trans (mul_le_mul_of_nonneg_right hle hb)
    · intro x hx y hy t u ht hu htu i
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hx i) ht
      have h2 := mul_le_mul_of_nonneg_left (hy i) hu
      have : t * (c * ev (b i)) + u * (c * ev (b i)) = c * ev (b i) := by rw [← add_mul, htu, one_mul]
      linarith

end Grp7
