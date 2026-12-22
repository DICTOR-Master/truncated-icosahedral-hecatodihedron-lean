module

public import Grp7.Tools

@[expose] public section

/-!
# Group 7: polars, matched planes, tangent planes and spheres for `ℤ[φ]` solids

General lemmas on the `ℤ[φ]` solids of `DictoNesting.Basic` (`faceSolid`, `cornerSolid`), in real terms:

* `polarIn ρ S`: the polar of `S` in the sphere `|x|² = ρ` about the centre; `polarIn_cornerSolid`: the polar of a hull
  of corners is the solid cut by the planes `p · x ≤ ρ` of its corners.
* `crossB`, `faceSolid_eq_of_match`: two lists of face planes cut the same solid when each plane of the first is a
  positive multiple of a plane of the second and every plane of the second is reached (one exact check per plane).
* `tangent_plane`: a plane `a · x = b` with `b² = ρ |a|²` touches the sphere `|x|² = ρ` at its pole `q = ρ a / b` only, and
  the ball lies on the side `a · x ≤ b`; `plane_cuts`: a plane nearer the centre (`b² < ρ |a|²`) cuts the open ball.
* `not_mem_interior_of_plane`: a point of a supporting plane is not an interior point.

With Claude (Anthropic).
-/

namespace Grp7

open Set DictoHeptahedraProof DictoNesting

variable {m n : ℕ}

/-- The dot product of `ℝ³` (as `Fin 3 → ℝ`). -/
def rdot (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- The squared length. -/
def rsq (x : Fin 3 → ℝ) : ℝ := rdot x x

/-- The polar of a set in the sphere of squared radius `ρ` about the centre `0`. -/
def polarIn (ρ : ℝ) (S : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) := {x | ∀ y ∈ S, rdot y x ≤ ρ}

lemma fLin_eq_rdot (f : ZV) (x : Fin 3 → ℝ) : fLin f x = rdot (evV f) x := by
  simp [fLin, rdot, evV]

lemma rdot_comm (x y : Fin 3 → ℝ) : rdot x y = rdot y x := by simp only [rdot]; ring

lemma rdot_evV (u v : ZV) : rdot (evV u) (evV v) = ev (zvDot u v) := by
  rw [← fLin_eq_rdot, fLin_evV]

lemma rsq_evV (u : ZV) : rsq (evV u) = ev (zvDot u u) := rdot_evV u u

lemma rsq_sub_evV (u v : ZV) : rsq (evV u - evV v) = ev (zvDot (zvSub u v) (zvSub u v)) := by
  rw [← evV_sub, rsq_evV]

lemma rsq_nonneg (x : Fin 3 → ℝ) : 0 ≤ rsq x := by
  simp only [rsq, rdot]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma eq_of_rsq_sub_eq_zero {x y : Fin 3 → ℝ} (h : rsq (x - y) = 0) : x = y := by
  simp only [rsq, rdot, Pi.sub_apply] at h
  have h0 : x 0 - y 0 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have h1 : x 1 - y 1 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have h2 : x 2 - y 2 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  funext i; fin_cases i <;> simp <;> linarith

/-- **The polar of a hull of corners is the solid cut by the corners' planes.** -/
theorem polarIn_cornerSolid (p : Fin n → ZV) (ρ : ZP) :
    polarIn (ev ρ) (cornerSolid p) = faceSolid p (fun _ => ρ) := by
  ext x
  constructor
  · intro h j
    rw [fLin_eq_rdot]; exact h _ (subset_convexHull ℝ _ ⟨j, rfl⟩)
  · intro h y hy
    have hl : IsLinearMap ℝ (fun y : Fin 3 → ℝ => rdot y x) :=
      ⟨fun u v => by simp only [rdot, Pi.add_apply]; ring,
       fun c u => by simp only [rdot, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine convexHull_min (t := {y : Fin 3 → ℝ | rdot y x ≤ ev ρ}) ?_ (convex_halfSpace_le hl _) hy
    rintro _ ⟨j, rfl⟩
    have := h j
    rw [fLin_eq_rdot] at this
    exact this

/-- Plane `a · x ≤ b` and plane `a' · x ≤ b'` bound the same half-space: `b, b' > 0` and `b a' = b' a`. -/
def crossB (a : ZV) (b : ZP) (a' : ZV) (b' : ZP) : Bool :=
  zpPos b && zpPos b' && decide (zvSmul b a' = zvSmul b' a)

lemma half_iff_of_cross {a a' : ZV} {b b' : ZP} (h : crossB a b a' b' = true) (x : Fin 3 → ℝ) :
    fLin a' x ≤ ev b' ↔ fLin a x ≤ ev b := by
  simp only [crossB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hb'⟩, he⟩ := h
  have p := ev_pos hb
  have p' := ev_pos hb'
  have e := congrArg (fun u => fLin u x) he
  simp only [fLin_smul] at e
  constructor
  · intro h1
    have : ev b' * fLin a x ≤ ev b' * ev b := by nlinarith
    exact le_of_mul_le_mul_left this p'
  · intro h1
    have : ev b * fLin a' x ≤ ev b * ev b' := by nlinarith
    exact le_of_mul_le_mul_left this p

/-- **Two plane lists cut the same solid** when plane `k` of the first bounds the same half-space as plane `σ k` of the
second and every plane of the second is reached. -/
theorem faceSolid_eq_of_match {a : Fin m → ZV} {b : Fin m → ZP} {a' : Fin n → ZV} {b' : Fin n → ZP}
    (σ : Fin m → Fin n) (h : ∀ k, crossB (a k) (b k) (a' (σ k)) (b' (σ k)) = true) (hs : ∀ j, ∃ k, σ k = j) :
    faceSolid a b = faceSolid a' b' := by
  ext x
  constructor
  · intro hx j
    obtain ⟨k, rfl⟩ := hs j
    exact (half_iff_of_cross (h k) x).2 (hx k)
  · intro hx k
    exact (half_iff_of_cross (h k) x).1 (hx (σ k))

/-- **Tangent plane.** If `b > 0`, `ρ > 0`, `b q = ρ a` (`q` is the pole of the plane) and `b² = ρ |a|²` (the plane is
at distance `√ρ` from the centre), then `q` lies on the plane and on the sphere `|x|² = ρ`, every other point of the
plane lies outside the sphere, and the ball `|x|² ≤ ρ` lies in the half-space `a · x ≤ b`. -/
theorem tangent_plane {a q : ZV} {b ρ : ZP} (hb : zpPos b = true) (hρ : zpPos ρ = true)
    (hq : zvSmul b q = zvSmul ρ a) (hn : zpMul b b = zpMul ρ (zvDot a a)) :
    fLin a (evV q) = ev b ∧ rsq (evV q) = ev ρ ∧
    (∀ x, fLin a x = ev b → ev ρ ≤ rsq x ∧ (rsq x = ev ρ → x = evV q)) ∧
    (∀ x, rsq x ≤ ev ρ → fLin a x ≤ ev b) := by
  have B := ev_pos hb
  have R := ev_pos hρ
  have hQ : ev b • evV q = ev ρ • evV a := by rw [← evV_smul, ← evV_smul, hq]
  have hN : ev b * ev b = ev ρ * rsq (evV a) := by rw [rsq_evV, ← ev_mul, ← ev_mul, hn]
  have hQi : ∀ i, evV q i = ev ρ / ev b * evV a i := by
    intro i
    have := congrFun hQ i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    field_simp
    linarith
  have hAQ : ∀ x, rdot (evV q) x = ev ρ / ev b * rdot (evV a) x := by
    intro x; simp only [rdot, hQi]; ring
  have hAA : rdot (evV a) (evV a) = ev b * ev b / ev ρ := by
    rw [hN]; simp only [rsq]; field_simp
  have h1 : fLin a (evV q) = ev b := by
    rw [fLin_eq_rdot, rdot_comm, hAQ, hAA]; field_simp
  have h2 : rsq (evV q) = ev ρ := by
    simp only [rsq]; rw [hAQ, ← fLin_eq_rdot, h1]; field_simp
  have hexp : ∀ x, rsq (x - evV q) = rsq x - 2 * rdot (evV q) x + rsq (evV q) := by
    intro x; simp only [rsq, rdot, Pi.sub_apply]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · intro x hx
    have hqx : rdot (evV q) x = ev ρ := by rw [hAQ, ← fLin_eq_rdot, hx]; field_simp
    have he := hexp x
    rw [hqx, h2] at he
    have hnn := rsq_nonneg (x - evV q)
    refine ⟨by linarith, fun hr => ?_⟩
    exact eq_of_rsq_sub_eq_zero (by linarith)
  · intro x hx
    have he := hexp x
    have hnn := rsq_nonneg (x - evV q)
    rw [h2] at he
    have hqx : rdot (evV q) x ≤ ev ρ := by linarith
    rw [hAQ] at hqx
    rw [fLin_eq_rdot]
    have h3 := mul_le_mul_of_nonneg_left hqx B.le
    field_simp at h3
    exact h3

/-- **A plane nearer the centre cuts the ball**: if `b > 0`, `ρ > 0` and `b² < ρ |a|²`, some point of the open ball
`|x|² < ρ` lies strictly beyond the plane `a · x = b`. -/
theorem plane_cuts {a : ZV} {b ρ : ZP} (hb : zpPos b = true) (hρ : zpPos ρ = true)
    (hn : zpPos (zpSub (zpMul ρ (zvDot a a)) (zpMul b b)) = true) :
    ∃ x, rsq x < ev ρ ∧ ev b < fLin a x := by
  have B := ev_pos hb
  have R := ev_pos hρ
  have H := ev_pos hn
  rw [ev_sub, ev_mul, ev_mul, ← rsq_evV] at H
  set N := rsq (evV a) with hNdef
  have hN : 0 < N := by
    by_contra h
    have h' := le_of_not_gt h
    nlinarith
  set d := ev b / N
  set r := Real.sqrt (ev ρ / N)
  have hr2 : r ^ 2 = ev ρ / N := Real.sq_sqrt (div_pos R hN).le
  have hd : 0 < d := div_pos B hN
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hdr : d < r := by
    have : d ^ 2 < r ^ 2 := by
      rw [hr2]; simp only [d]; rw [div_pow, div_lt_div_iff₀ (by positivity) hN]; nlinarith
    nlinarith
  set t := (d + r) / 2
  refine ⟨t • evV a, ?_, ?_⟩
  · have : rsq (t • evV a) = t ^ 2 * N := by simp only [hNdef, rsq, rdot, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    have ht : t ^ 2 < r ^ 2 := by
      have h0 : 0 < t := by simp only [t]; linarith
      have h1 : t < r := by simp only [t]; linarith
      nlinarith
    calc t ^ 2 * N < r ^ 2 * N := mul_lt_mul_of_pos_right ht hN
      _ = ev ρ := by rw [hr2]; field_simp
  · rw [map_smul, smul_eq_mul, fLin_eq_rdot, ← rsq, ← hNdef]
    have : d * N = ev b := by simp only [d]; field_simp
    have h1 : d < t := by simp only [t]; linarith
    nlinarith

/-- **A point on a supporting plane is not an interior point** of the set (the plane's normal `a` is not zero). -/
theorem not_mem_interior_of_plane {S : Set (Fin 3 → ℝ)} {a : ZV} {β : ℝ} {x : Fin 3 → ℝ}
    (hS : ∀ y ∈ S, fLin a y ≤ β) (hx : fLin a x = β) (ha : zpPos (zvDot a a) = true) : x ∉ interior S := by
  intro h
  rw [mem_interior_iff_mem_nhds] at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  set A := evV a
  have hA : 0 < fLin a A := by rw [fLin_evV]; exact ev_pos ha
  set t := ε / (2 * (‖A‖ + 1))
  have ht : 0 < t := by positivity
  have hy : x + t • A ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : t * ‖A‖ ≤ t * (‖A‖ + 1) := by nlinarith
    have h2 : t * (‖A‖ + 1) = ε / 2 := by simp only [t]; field_simp
    linarith
  have := hS _ hy
  rw [map_add, map_smul, smul_eq_mul, hx] at this
  nlinarith

end Grp7
