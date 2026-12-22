module

public import Grp7.Rec009
public import Grp7.Sphere

@[expose] public section

/-!
# Record 009 (The DICTO Hecatogdoecontahedron): the compound in real terms, the midsphere touch, self-duality

Frame and data as in `Grp7.Rec009` (the golden cycle's frame, corners × 228; the midsphere `|x|² = r2 = 342²` is the
paper's sphere of squared radius `9/4`). On top of `Grp7.Rec009`, stated for points of space (`Grp7.Sphere`):

* `polar_h`, `polar_o`: the polar of `H` in the midsphere is `O` (the hull of `qc`), and the polar of `O` is `H`: the
  compound is self-dual; `o_scaled`: `O` is `(6 − 3φ)` times the golden cycle's `O`.
* **The midsphere touch** (`midsphere_touch`): for each of the 90 faces of `H` with three or four corners, the face plane
  touches the midsphere at the pole `qc i` only, `qc i` lies on that face of `H`, and the ball lies on `H`'s side of the
  plane; `midsphere_cuts`: each of the 12 five-cornered face planes cuts the open ball.
* `o_corners`: 90 corners of `O` lie on the midsphere and on faces of `H`, the other 12 beyond the midsphere and outside
  `H`; `h_not_in_o`, `o_not_in_int_h`: no corner of `H` lies in `O`, no corner of `O` in the interior of `H`.
* `ti_edges_real`: the 90 listed pairs are exactly the shortest pairs of corners of `TI`; `ti_midsphere`: every corner of
  `TI` at one distance, every edge midpoint on the midsphere, every point of an edge line outside it (the midsphere
  touches each edge at its midpoint); `o_mid_real`: the corners of `O` on the midsphere are exactly the 90 edge
  midpoints; `rti_mid_real`: so are the corners of the core `rTI`.
* `core_real`, `hull_real`: `H ∩ O = rTI`, the hull of `H ∪ O` is `jtI`; `polar_core`: the polar of `rTI` is `jtI`.
* `face_counts_o`, `face_counts_rti`, `face_counts_jti`: corners on each face plane of `O` (20 with six, 60 with four),
  `rTI` (12 with five, 20 with six, 60 with three) and `jtI` (90 with four).

With Claude (Anthropic).
-/

namespace Grp7.Rec009b

open Set DictoHeptahedraProof DictoNesting Grp7.Rec009
open scoped Pointwise

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem r2_pos : zpPos r2 = true := by decide

theorem hB_pos : ∀ i, zpPos (hB i) = true := by decide +kernel

theorem hA_norm : ∀ i, zpPos (zvDot (hA i) (hA i)) = true := by decide +kernel

/-- **The polar of `H` in the midsphere is `O`.** -/
theorem polar_h : polarIn (ev r2) (cornerSolid hP) = cornerSolid qc := by
  rw [polarIn_cornerSolid]; exact polO_eq

/-- **The polar of `O` in the midsphere is `H`**: the compound is self-dual. -/
theorem polar_o : polarIn (ev r2) (cornerSolid qc) = cornerSolid hP := by
  rw [polarIn_cornerSolid, ← h_two]
  refine faceSolid_eq_of_match id ?_ (fun j => ⟨j, rfl⟩)
  decide +kernel

/-- **`O` at the compound's size is `(6 − 3φ)` times the golden cycle's `O`.** -/
theorem o_scaled : cornerSolid qc = ev (6, -3) • cornerSolid oP := by
  rw [← cornerSolid_smul]
  exact le_antisymm (cornerSolid_mono qc_eq_o.2) (cornerSolid_mono qc_eq_o.1)

/-- **The midsphere touches the 90 faces of `H` with three or four corners**: the face plane meets the sphere only at the
pole `qc i`, which lies on that face of `H`, and the ball lies on `H`'s side of the plane. -/
theorem midsphere_touch : ∀ i, (nOn i = 3 ∨ nOn i = 4) →
    evV (qc i) ∈ faceSolid hA hB ∧ fLin (hA i) (evV (qc i)) = ev (hB i) ∧ rsq (evV (qc i)) = ev r2 ∧
    (∀ x, fLin (hA i) x = ev (hB i) → ev r2 ≤ rsq x ∧ (rsq x = ev r2 → x = evV (qc i))) ∧
    (∀ x, rsq x ≤ ev r2 → fLin (hA i) x ≤ ev (hB i)) := by
  intro i hi
  rcases face_kinds i with ⟨_, hn, hin, _⟩ | ⟨h5, _, _⟩
  · obtain ⟨t1, t2, t3, t4⟩ := tangent_plane (hB_pos i) r2_pos (qc_polar i) hn
    exact ⟨by simpa using corner_mem_faceSolid hin 0, t1, t2, t3, t4⟩
  · omega

/-- **The 12 five-cornered face planes cut the open ball** of the midsphere. -/
theorem midsphere_cuts : ∀ i, nOn i = 5 → ∃ x, rsq x < ev r2 ∧ ev (hB i) < fLin (hA i) x := by
  intro i hi
  rcases face_kinds i with ⟨h34, _⟩ | ⟨_, hc, _⟩
  · omega
  · exact plane_cuts (hB_pos i) r2_pos hc

theorem qc_far : ∀ i, nOn i = 5 → zpPos (zpSub (zvDot (qc i) (qc i)) r2) = true := by decide +kernel

/-- **90 corners of `O` lie on the midsphere and on faces of `H`; the other 12 lie beyond the midsphere, outside `H`.** -/
theorem o_corners : ∀ i, (rsq (evV (qc i)) = ev r2 ∧ evV (qc i) ∈ faceSolid hA hB ∧
      fLin (hA i) (evV (qc i)) = ev (hB i)) ∨
    (ev r2 < rsq (evV (qc i)) ∧ evV (qc i) ∉ faceSolid hA hB) := by
  intro i
  rcases face_kinds i with ⟨h34, _⟩ | ⟨h5, _, hout⟩
  · obtain ⟨hin, hon, hr, _⟩ := midsphere_touch i h34
    exact Or.inl ⟨hr, hin, hon⟩
  · refine Or.inr ⟨?_, fun hm => ?_⟩
    · have := ev_pos (qc_far i h5); rw [ev_sub, ← rsq_evV] at this; linarith
    · have := hm i
      have h2 := ev_pos hout
      rw [ev_sub, ← fLin_evV] at h2
      linarith

/-- **No corner of `H` lies in `O`.** -/
theorem h_not_in_o : ∀ k, evV (hP k) ∉ cornerSolid qc := by
  rw [← polO_eq]; exact h_out_o

/-- **No corner of `O` lies in the interior of `H`.** -/
theorem o_not_in_int_h : ∀ i, evV (qc i) ∉ interior (cornerSolid hP) := by
  intro i
  rw [← h_two]
  rcases o_corners i with ⟨_, _, hon⟩ | ⟨_, hout⟩
  · exact not_mem_interior_of_plane (fun y hy => hy i) hon (hA_norm i)
  · exact fun h => hout (interior_subset h)

theorem ti_pairs : ∀ i j, i ≠ j → (d2 (tiP i) (tiP j) = tiE ∧ ∃ e, (e1 e = i ∧ e2 e = j) ∨ (e1 e = j ∧ e2 e = i)) ∨
    zpPos (zpSub (d2 (tiP i) (tiP j)) tiE) = true := by decide +kernel

/-- **The edges of `TI`**: the 90 listed pairs are at squared distance `tiE`, no two corners are nearer, and every pair
at that distance is listed. -/
theorem ti_edges_real : (∀ e, rsq (evV (tiP (e1 e)) - evV (tiP (e2 e))) = ev tiE) ∧
    (∀ i j, i ≠ j → ev tiE ≤ rsq (evV (tiP i) - evV (tiP j))) ∧
    (∀ i j, i ≠ j → rsq (evV (tiP i) - evV (tiP j)) = ev tiE →
      ∃ e, (e1 e = i ∧ e2 e = j) ∨ (e1 e = j ∧ e2 e = i)) := by
  refine ⟨fun e => ?_, fun i j hij => ?_, fun i j hij h => ?_⟩
  · rw [rsq_sub_evV]; exact congrArg ev (ti_edges.1 e)
  · rw [rsq_sub_evV]
    show ev tiE ≤ ev (d2 (tiP i) (tiP j))
    rcases ti_pairs i j hij with ⟨h, _⟩ | h
    · exact (congrArg ev h).ge
    · have := ev_pos h; rw [ev_sub] at this; linarith
  · rw [rsq_sub_evV] at h
    change ev (d2 (tiP i) (tiP j)) = ev tiE at h
    rcases ti_pairs i j hij with ⟨_, he⟩ | h'
    · exact he
    · have := ev_pos h'; rw [ev_sub] at this; linarith

/-- The midpoint of edge `e` of `TI`. -/
noncomputable def tiMid (e : Fin 90) : Fin 3 → ℝ := (1 / 2 : ℝ) • (evV (tiP (e1 e)) + evV (tiP (e2 e)))

lemma mid_of_two {q u v : ZV} (h : zvSmul (2, 0) q = zvAdd u v) : evV q = (1 / 2 : ℝ) • (evV u + evV v) := by
  have e := congrArg evV h
  rw [evV_smul, evV_add] at e
  have h2 : ev ((2 : ℤ), (0 : ℤ)) = 2 := by simp [ev]
  rw [h2] at e
  rw [← e, smul_smul]; norm_num

/-- The squared radius of `TI`'s corners in this frame. -/
def tiR : ZP := (142956, -12996)

theorem ti_rad : ∀ k, zvDot (tiP k) (tiP k) = tiR := by decide +kernel

theorem mid_rad : ∀ e, zvDot (zvAdd (tiP (e1 e)) (tiP (e2 e))) (zvAdd (tiP (e1 e)) (tiP (e2 e))) =
    zpMul (4, 0) r2 := by decide +kernel

/-- **The midsphere of `TI`**: every corner of `TI` lies at squared distance `tiR`, every edge midpoint on the midsphere,
and every point of the line through an edge lies on or outside the midsphere (it touches each edge at its midpoint). -/
theorem ti_midsphere : (∀ k, rsq (evV (tiP k)) = ev tiR) ∧ (∀ e, rsq (tiMid e) = ev r2) ∧
    (∀ e (t : ℝ), ev r2 ≤ rsq ((1 - t) • evV (tiP (e1 e)) + t • evV (tiP (e2 e)))) := by
  have hm : ∀ e, rsq (tiMid e) = ev r2 := by
    intro e
    have h := congrArg ev (mid_rad e)
    rw [← rsq_evV, evV_add, ev_mul] at h
    have h4 : ev ((4 : ℤ), (0 : ℤ)) = 4 := by simp [ev]
    rw [h4] at h
    have : rsq (tiMid e) = rsq (evV (tiP (e1 e)) + evV (tiP (e2 e))) / 4 := by
      simp only [tiMid, rsq, rdot, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [this, h]; ring
  refine ⟨fun k => by rw [rsq_evV, ti_rad], hm, fun e t => ?_⟩
  have h1 : rsq (evV (tiP (e1 e))) = rsq (evV (tiP (e2 e))) := by rw [rsq_evV, rsq_evV, ti_rad, ti_rad]
  have key : rsq ((1 - t) • evV (tiP (e1 e)) + t • evV (tiP (e2 e))) = rsq (tiMid e) +
      (t - 1 / 2) ^ 2 * rsq (evV (tiP (e2 e)) - evV (tiP (e1 e))) +
      (t - 1 / 2) * (rsq (evV (tiP (e2 e))) - rsq (evV (tiP (e1 e)))) := by
    simp only [tiMid, rsq, rdot, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [key, hm, h1, sub_self, mul_zero, add_zero]
  nlinarith [rsq_nonneg (evV (tiP (e2 e)) - evV (tiP (e1 e))), sq_nonneg (t - 1 / 2)]

theorem qc_rad : ∀ i, zvDot (qc i) (qc i) = r2 ∨ zpPos (zpSub (zvDot (qc i) (qc i)) r2) = true := by decide +kernel

/-- **The corners of `O` on the midsphere are exactly the 90 edge midpoints of `TI`**; the others lie beyond it. -/
theorem o_mid_real : {x | ∃ i, x = evV (qc i) ∧ rsq x = ev r2} = range tiMid ∧
    (∀ i, rsq (evV (qc i)) = ev r2 ∨ ev r2 < rsq (evV (qc i))) ∧
    ((List.finRange 102).filter fun i => decide (zvDot (qc i) (qc i) = r2)).length = 90 := by
  refine ⟨?_, fun i => ?_, o_mid.2.2⟩
  · ext x
    constructor
    · rintro ⟨i, rfl, hr⟩
      rw [rsq_evV] at hr
      rcases qc_rad i with h | h
      · obtain ⟨e, he⟩ := o_mid.2.1 i h
        exact ⟨e, (mid_of_two he).symm⟩
      · have := ev_pos h; rw [ev_sub] at this; linarith
    · rintro ⟨e, rfl⟩
      obtain ⟨i, h1, h2⟩ := o_mid.1 e
      exact ⟨i, (mid_of_two h1).symm, ti_midsphere.2.1 e⟩
  · rw [rsq_evV]
    rcases qc_rad i with h | h
    · exact Or.inl (by rw [h])
    · right; have := ev_pos h; rw [ev_sub] at this; linarith

/-- **The corners of the core `rTI` are exactly the edge midpoints of `TI`, all on the midsphere.** -/
theorem rti_mid_real : range (fun k => evV (rtiP k)) = range tiMid ∧ ∀ k, rsq (evV (rtiP k)) = ev r2 := by
  refine ⟨?_, fun k => by rw [rsq_evV, rti_mid.2.2 k]⟩
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨e, he⟩ := rti_mid.2.1 k
    exact ⟨e, (mid_of_two he).symm⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨k, hk⟩ := rti_mid.1 e
    exact ⟨k, mid_of_two hk⟩

/-- **The common core `H ∩ O` is the rectified truncated icosahedron `rTI`.** -/
theorem core_real : cornerSolid hP ∩ cornerSolid qc = cornerSolid rtiP := by
  rw [← h_two, ← polO_eq]; exact core_eq

/-- **The hull of `H` and `O` together is the joined truncated icosahedron `jtI`.** -/
theorem hull_real : convexHull ℝ (cornerSolid hP ∪ cornerSolid qc) = cornerSolid jtiP := by
  rw [← hull_eq]
  apply le_antisymm
  · refine convexHull_min (union_subset (convexHull_mono ?_) (convexHull_mono ?_)) (convex_convexHull ℝ _)
    · rintro _ ⟨k, rfl⟩; exact ⟨Fin.castAdd 102 k, by simp⟩
    · rintro _ ⟨k, rfl⟩; exact ⟨Fin.natAdd 80 k, by simp⟩
  · refine convexHull_mono ?_
    rintro _ ⟨k, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · left; simp only [Fin.append_left]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
    · right; simp only [Fin.append_right]; exact subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Corner `k` of `rTI` is the pole of face plane `sigJ k` of `jtI`. -/
def sigJ : Fin 90 → Fin 90 := ![42, 15, 16, 45, 43, 58, 39, 14, 57, 44, 41, 37, 38, 56, 5, 13, 88, 19, 86, 21, 11, 65,
  9, 63, 85, 20, 12, 64, 28, 71, 32, 23, 82, 51, 1, 53, 40, 25, 33, 22, 81, 72, 89, 35, 48, 78, 8, 83, 70, 87, 36, 7, 84,
  60, 30, 62, 27, 73, 34, 69, 80, 55, 2, 54, 0, 52, 3, 46, 79, 49, 77, 50, 4, 47, 6, 76, 24, 67, 68, 59, 29, 10, 74, 66,
  75, 61, 31, 17, 26, 18]

/-- **The polar of the core `rTI` in the midsphere is the hull `jtI`.** -/
theorem polar_core : polarIn (ev r2) (cornerSolid rtiP) = cornerSolid jtiP := by
  rw [polarIn_cornerSolid, ← jti_two]
  refine faceSolid_eq_of_match sigJ ?_ ?_ <;> decide +kernel

/-- Corners of `O` on its face plane `j` (the plane `hP j · x = r2`). -/
def nOnO (j : Fin 80) : ℕ := ((List.finRange 102).filter fun i => decide (zvDot (hP j) (qc i) = r2)).length

/-- **`O`'s 80 face planes: 20 hold six corners, 60 hold four.** -/
theorem face_counts_o : (∀ j, nOnO j = 6 ∨ nOnO j = 4) ∧
    ((List.finRange 80).filter fun j => decide (nOnO j = 6)).length = 20 ∧
    ((List.finRange 80).filter fun j => decide (nOnO j = 4)).length = 60 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def nOnR (i : Fin 92) : ℕ := ((List.finRange 90).filter fun k => decide (zvDot (rtiA i) (rtiP k) = rtiB i)).length

/-- **`rTI`'s 92 face planes: 12 hold five corners, 20 six, 60 three.** -/
theorem face_counts_rti : ((List.finRange 92).filter fun i => decide (nOnR i = 5)).length = 12 ∧
    ((List.finRange 92).filter fun i => decide (nOnR i = 6)).length = 20 ∧
    ((List.finRange 92).filter fun i => decide (nOnR i = 3)).length = 60 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def nOnJ (i : Fin 90) : ℕ := ((List.finRange 92).filter fun k => decide (zvDot (jtiA i) (jtiP k) = jtiB i)).length

/-- **`jtI`'s 90 face planes each hold four corners.** -/
theorem face_counts_jti : ∀ i, nOnJ i = 4 := by decide +kernel

end Grp7.Rec009b
