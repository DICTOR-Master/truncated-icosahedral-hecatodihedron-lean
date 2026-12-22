module

public import DictoNesting.Hull

@[expose] public section

/-!
# The hull of the corners is the solid of the face planes, from face fans

A second certificate for `faceSolid a b = cornerSolid p`, linear in the number of face corners. With the corners
`vⱼ,₀, …, vⱼ,ₘ₋₁` of each face `j` in cyclic order, a point `x` of the solid lies in the cone of a face maximising
`aⱼ · x / bⱼ`; there it is on the inner side of every edge plane (each edge's cross product is a positive multiple of
`bᵢ aⱼ − bⱼ aᵢ` for the face `i` across it), so it lies in a fan tetrahedron `0, vⱼ,₀, vⱼ,ₖ, vⱼ,ₖ₊₁` (Cramer's rule).
The origin is the midpoint of a corner and its opposite corner, so the tetrahedron lies in the hull of the corners.
The cover argument is the one of `DictoNesting.VolFan` (`polyP_sub`), restated here with only the conditions it uses.

With Claude (Anthropic).
-/

namespace DictoNesting.HullFan

open Set DictoHeptahedraProof

/-- Dot product on `Fin 3 → ℝ`. -/
def dot3 (p q : Fin 3 → ℝ) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- Cross product on `Fin 3 → ℝ`. -/
def cross3 (p q : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

/-- Triple product `p · (q × r)`. -/
def trip (p q r : Fin 3 → ℝ) : ℝ := dot3 p (cross3 q r)

lemma trip_eq_dot (p q r : Fin 3 → ℝ) : trip p q r = dot3 r (cross3 p q) := by
  simp [trip, dot3, cross3]; ring
lemma trip_eq_dot' (p q r : Fin 3 → ℝ) : trip p q r = dot3 p (cross3 q r) := rfl
lemma trip_swap23 (p q r : Fin 3 → ℝ) : trip p q r = -trip p r q := by simp [trip, dot3, cross3]; ring
lemma trip_swap12 (p q r : Fin 3 → ℝ) : trip p q r = -trip q p r := by simp [trip, dot3, cross3]; ring

lemma dot3_comb3 (c u w z : Fin 3 → ℝ) (α β γ : ℝ) :
    dot3 c (α • u + β • w + γ • z) = α * dot3 c u + β * dot3 c w + γ * dot3 c z := by
  simp [dot3]; ring

lemma dot3_sub_smul (x u w : Fin 3 → ℝ) (μ s t : ℝ) :
    dot3 x (μ • (s • u - t • w)) = μ * (s * dot3 u x - t * dot3 w x) := by
  simp [dot3]; ring

lemma cramer (p q r x : Fin 3 → ℝ) :
    trip p q r • x = trip x q r • p + trip p x r • q + trip p q x • r := by
  funext i; fin_cases i <;> simp [trip, dot3, cross3] <;> ring

/-- The solid of the face planes. -/
def polyP {nF : ℕ} (a : Fin nF → Fin 3 → ℝ) (b : Fin nF → ℝ) : Set (Fin 3 → ℝ) := {x | ∀ j, dot3 (a j) x ≤ b j}

/-- The cover certificate: corners on their faces in cyclic order, each edge between two faces, fan triangles positive. -/
structure CoverCert {nF : ℕ} (a : Fin nF → Fin 3 → ℝ) (b : Fin nF → ℝ) (m : Fin nF → ℕ)
    (v : Fin nF → ℕ → Fin 3 → ℝ) : Prop where
  nF_pos : 0 < nF
  b_pos : ∀ j, 0 < b j
  m_ge : ∀ j, 3 ≤ m j
  cyc : ∀ j, v j (m j) = v j 0
  on_face : ∀ j, ∀ k < m j, dot3 (a j) (v j k) = b j
  edge : ∀ j, ∀ k < m j, ∃ (i : Fin nF) (μ : ℝ), 0 < μ ∧ cross3 (v j k) (v j (k + 1)) = μ • (b i • a j - b j • a i)
  tri_pos : ∀ j, ∀ k, 1 ≤ k → k + 1 < m j → 0 < trip (v j 0) (v j k) (v j (k + 1))

variable {nF : ℕ} {a : Fin nF → Fin 3 → ℝ} {b : Fin nF → ℝ} {m : Fin nF → ℕ} {v : Fin nF → ℕ → Fin 3 → ℝ}

lemma edge_side (hc : CoverCert a b m v) {x : Fin 3 → ℝ} {j : Fin nF}
    (hj : ∀ i, dot3 (a i) x / b i ≤ dot3 (a j) x / b j) {k : ℕ} (hk : k < m j) :
    0 ≤ dot3 x (cross3 (v j k) (v j (k + 1))) := by
  obtain ⟨i, μ, hμ, he⟩ := hc.edge j k hk
  rw [he, dot3_sub_smul]
  have hbi := hc.b_pos i; have hbj := hc.b_pos j
  have h := hj i
  rw [div_le_div_iff₀ hbi hbj] at h
  exact mul_nonneg hμ.le (by linarith)

/-- **Cover**: every point of the solid is `α vⱼ,₀ + β vⱼ,ₖ + γ vⱼ,ₖ₊₁` with `α, β, γ ≥ 0`, `α + β + γ ≤ 1`. -/
lemma polyP_cover (hc : CoverCert a b m v) {x : Fin 3 → ℝ} (hx : x ∈ polyP a b) :
    ∃ j : Fin nF, ∃ k, 1 ≤ k ∧ k + 2 ≤ m j ∧ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ ≤ 1 ∧
      x = α • v j 0 + β • v j k + γ • v j (k + 1) := by
  have : Nonempty (Fin nF) := ⟨⟨0, hc.nF_pos⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => dot3 (a i) x / b i) Finset.univ_nonempty
  have hj' : ∀ i, dot3 (a i) x / b i ≤ dot3 (a j) x / b j := fun i => hj i (Finset.mem_univ _)
  have hm := hc.m_ge j
  set σ : ℕ → ℝ := fun k => trip (v j 0) (v j k) x
  have hσ1 : 0 ≤ σ 1 := by
    simp only [σ]; rw [trip_eq_dot]; have := edge_side hc hj' (k := 0) (by omega); simpa using this
  have hσm : σ (m j - 1) ≤ 0 := by
    simp only [σ]
    have := edge_side hc hj' (k := m j - 1) (by omega)
    rw [show m j - 1 + 1 = m j by omega, hc.cyc] at this
    rw [trip_swap12, trip_eq_dot]; linarith
  have hex : ∃ k, 1 ≤ k ∧ k + 2 ≤ m j ∧ σ (k + 1) ≤ 0 :=
    ⟨m j - 2, by omega, by omega, by rw [show m j - 2 + 1 = m j - 1 by omega]; exact hσm⟩
  classical
  let k := Nat.find hex
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
  have hk0 : 0 ≤ σ k := by
    by_cases h1 : k = 1
    · rw [h1]; exact hσ1
    · by_contra hneg
      push Not at hneg
      have := Nat.find_min hex (m := k - 1) (by omega)
      exact this ⟨by omega, by omega, by rw [show k - 1 + 1 = k by omega]; exact hneg.le⟩
  have hD := hc.tri_pos j k hk1 (by omega)
  set D := trip (v j 0) (v j k) (v j (k + 1))
  have hα : 0 ≤ trip x (v j k) (v j (k + 1)) := by rw [trip_eq_dot']; exact edge_side hc hj' (by omega)
  have hβ : 0 ≤ trip (v j 0) x (v j (k + 1)) := by rw [trip_swap23]; simp only [σ] at hk3; linarith
  have hcr := cramer (v j 0) (v j k) (v j (k + 1)) x
  have hx' : x = (trip x (v j k) (v j (k + 1)) / D) • v j 0 + (trip (v j 0) x (v j (k + 1)) / D) • v j k +
      (σ k / D) • v j (k + 1) := by
    funext i
    have := congrFun hcr i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢
    field_simp
    linarith
  refine ⟨j, k, hk1, hk2, _, _, _, div_nonneg hα hD.le, div_nonneg hβ hD.le, div_nonneg hk0 hD.le, ?_, hx'⟩
  have hsum := hx j
  rw [hx', dot3_comb3, hc.on_face j 0 (by omega), hc.on_face j k (by omega), hc.on_face j (k + 1) (by omega)] at hsum
  have hb := hc.b_pos j
  have : (trip x (v j k) (v j (k + 1)) / D + trip (v j 0) x (v j (k + 1)) / D + σ k / D) * b j ≤ 1 * b j := by
    linarith
  exact le_of_mul_le_mul_right this hb

/-! ### The certificate on exact `ℤ[φ]` data -/

lemma dot3_evV (u w : ZV) : dot3 (evV u) (evV w) = ev (zvDot u w) := by
  rw [← fLin_evV]; simp [dot3, fLin, evV]

lemma cross3_evV (u w : ZV) : cross3 (evV u) (evV w) = evV (zvCross u w) := by
  funext i; fin_cases i <;> simp [cross3, evV, zvCross, ev_sub, ev_mul]

lemma trip_evV (u w z : ZV) : trip (evV u) (evV w) (evV z) = ev (zvDet u w z) := by
  rw [trip_eq_dot', cross3_evV, dot3_evV, zvDet]

/-- The corner of face `j` at fan position `k` (cyclic). -/
def zfc {nF nP : ℕ} (P : Fin nP → ZV) (L : Fin nF → List (Fin nP)) (j : Fin nF) (k : ℕ) : ZV :=
  match (L j)[k % (L j).length]? with
  | some i => P i
  | none => ((0, 0), (0, 0), (0, 0))

/-- The kernel-checkable cover certificate on exact data. -/
structure ZCover {nF nP : ℕ} (A : Fin nF → ZV) (B : Fin nF → ZP) (P : Fin nP → ZV) (L : Fin nF → List (Fin nP))
    (g : Fin nF → ℕ → Fin nF) (μn : Fin nF → ℕ → ZP) (μd : ℕ) : Prop where
  nF_pos : 0 < nF
  μd_pos : 0 < μd
  b_pos : ∀ j, zpPos (B j) = true
  m_ge : ∀ j, 3 ≤ (L j).length
  on_face : ∀ j, ∀ k < (L j).length, zvDot (A j) (zfc P L j k) = B j
  edge : ∀ j, ∀ k < (L j).length, zpPos (μn j k) = true ∧
    zvSmul ((μd : ℤ), 0) (zvCross (zfc P L j k) (zfc P L j (k + 1))) =
      zvSmul (μn j k) (zvSub (zvSmul (B (g j k)) (A j)) (zvSmul (B j) (A (g j k))))
  tri_pos : ∀ j, ∀ k < (L j).length, 1 ≤ k → k + 1 < (L j).length →
    zpPos (zvDet (zfc P L j 0) (zfc P L j k) (zfc P L j (k + 1))) = true

lemma coverCert_of_zcover {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ}
    (h : ZCover A B P L g μn μd) :
    CoverCert (fun j => evV (A j)) (fun j => ev (B j)) (fun j => (L j).length) (fun j k => evV (zfc P L j k)) where
  nF_pos := h.nF_pos
  b_pos j := ev_pos (h.b_pos j)
  m_ge := h.m_ge
  cyc j := by simp [zfc]
  on_face j k hk := by rw [dot3_evV, h.on_face j k hk]
  edge j k hk := by
    obtain ⟨hμ, he⟩ := h.edge j k hk
    refine ⟨g j k, ev (μn j k) / μd, div_pos (ev_pos hμ) (by exact_mod_cast h.μd_pos), ?_⟩
    have e := congrArg evV he
    rw [evV_smul, evV_smul, evV_sub, evV_smul, evV_smul, ← cross3_evV] at e
    have hd : ev ((μd : ℤ), 0) = (μd : ℝ) := by simp [ev]
    rw [hd] at e
    have hμd : (μd : ℝ) ≠ 0 := by exact_mod_cast h.μd_pos.ne'
    funext i
    have := congrFun e i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
    field_simp
    linarith
  tri_pos j k hk1 hk2 := by rw [trip_evV]; exact ev_pos (h.tri_pos j k (by omega) hk1 hk2)

lemma zfc_mem {nF nP : ℕ} (P : Fin nP → ZV) (L : Fin nF → List (Fin nP)) (j : Fin nF) (k : ℕ)
    (hL : 0 < (L j).length) : ∃ i, zfc P L j k = P i := by
  refine ⟨(L j)[k % (L j).length]'(Nat.mod_lt _ hL), ?_⟩
  simp [zfc, List.getElem?_eq_getElem (Nat.mod_lt _ hL)]

lemma evV_zvNeg (u : ZV) : evV (zvNeg u) = -evV u := by
  funext i; fin_cases i <;> simp [evV, zvNeg, zpNeg, ev] <;> ring

/-- **The hull of the corners is the solid of the face planes**, from a cover certificate, the check that every corner
satisfies every face plane, and a pair of opposite corners (so the origin is in the hull). -/
theorem faceSolid_eq_cornerSolid_cover {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV}
    {L : Fin nF → List (Fin nP)} {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ}
    (h : ZCover A B P L g μn μd) (hin : insideB A B P = true) {q q' : Fin nP} (hq : P q' = zvNeg (P q)) :
    faceSolid A B = cornerSolid P := by
  refine Set.Subset.antisymm ?_ (cornerSolid_subset_faceSolid hin)
  intro x hx
  have hc := coverCert_of_zcover h
  have hxP : x ∈ polyP (fun j => evV (A j)) (fun j => ev (B j)) := by
    intro j
    have := hx j
    have e : fLin (A j) x = dot3 (evV (A j)) x := by simp [fLin, dot3, evV]
    rw [e] at this; exact this
  obtain ⟨j, k, hk1, hk2, α, β, γ, hα, hβ, hγ, hs, rfl⟩ := polyP_cover hc hxP
  show _ ∈ convexHull ℝ (range fun i => evV (P i))
  have hconv := convex_convexHull ℝ (range fun i => evV (P i))
  have hmem : ∀ k', evV (zfc P L j k') ∈ convexHull ℝ (range fun i => evV (P i)) := by
    intro k'
    obtain ⟨i, hi⟩ := zfc_mem P L j k' (by have := h.m_ge j; omega)
    rw [hi]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have h0 : (0 : Fin 3 → ℝ) ∈ convexHull ℝ (range fun i => evV (P i)) := by
    have h1 : evV (P q) ∈ convexHull ℝ (range fun i => evV (P i)) := subset_convexHull ℝ _ ⟨q, rfl⟩
    have h2 : evV (P q') ∈ convexHull ℝ (range fun i => evV (P i)) := subset_convexHull ℝ _ ⟨q', rfl⟩
    have := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • evV (P q) + (1 / 2 : ℝ) • evV (P q') = 0 := by
      rw [hq, evV_zvNeg, smul_neg]; abel
    rwa [e] at this
  have key := hconv.sum_mem (t := Finset.univ) (w := ![α, β, γ, 1 - α - β - γ])
    (z := ![evV (zfc P L j 0), evV (zfc P L j k), evV (zfc P L j (k + 1)), 0])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_four]; try ring)
    (by intro i _; fin_cases i <;> simp [hmem, h0])
  simpa [Fin.sum_univ_four, add_assoc] using key

end DictoNesting.HullFan
