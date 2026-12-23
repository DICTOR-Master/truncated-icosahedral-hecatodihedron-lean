module

public import DictoNesting.HullFan
public import Grp7.Rec009b

@[expose] public section

/-!
# Record 016 (The DICTO Truncated-Icosahedral Hecatodihedron `H`, §3): the Shield apices and the pentakis dodecahedron

Frame: the golden cycle's (the paper's coordinates times 228); the truncated icosahedron's midsphere is `|x|² = r2 = 342²`
(the paper's radius `3/2`). Proved, exactly in `ℤ[φ]` with real-space statements:

* `pk_poles`, `pk_two`, `pk_polar`, `pk_polar_ti`: the 32 poles `pkP i` of the face planes of `TI` in the midsphere span
  the **canonical pentakis dodecahedron**: the polar of `TI` in its midsphere is the hull of the 32 poles, which is also
  the solid of the 60 planes `tiP j · x ≤ r2`, and its polar is `TI` again;
* `pk_degrees`, `pk_deg_eq`: 12 of its corners lie on five of its face planes (the five-fold corners, poles of the
  pentagons) and 20 on six (the three-fold corners, poles of the hexagons);
* `shield_apices`: **the corners of `H` that are not corners of `TI` (the 20 Shield apices) are exactly the 20
  three-fold corners of the canonical pentakis dodecahedron**; `h_corners`, `h_hull`: so `H`'s 80 corners are `TI`'s 60
  and these 20, and `H` is the hull of `TI` and the 20 points;
* `h_planes`: **`H` is the joined truncated icosahedron `jtI` cut by `TI`'s 12 pentagon planes** (`pent_ok`: the
  pentagon planes are exactly `TI`'s planes with five corners), and `pk5_cut`: the 12 five-fold corners of the pentakis
  dodecahedron are cut off (they lie outside `H`).

The hull of the pentakis dodecahedron is certified by its face fans (`pk_cover`, `DictoNesting.HullFan`), with the planes
`tiP j · x ≤ r2` and the 32 poles.

With Claude (Anthropic).
-/

namespace Grp7.Rec016b

open Set DictoHeptahedraProof DictoNesting Grp7.Rec009 Grp7.Rec009b

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The canonical pentakis dodecahedron's face normals: the corners of `TI` (its polar). -/
def pkA : Fin 60 → ZV := tiP

/-- Its face offsets: all `r2`. -/
def pkB : Fin 60 → ZP := fun _ => r2

/-- The 32 corners of the canonical pentakis dodecahedron: `pkP i` is the pole of `TI`'s face plane `i` in the midsphere
(`pk_poles`). -/
def pkP : Fin 32 → ZV := ![((0, 0), (-684, 342), (-342, 0)),
  ((0, 0), (684, -342), (-342, 0)),
  ((-162, 216), (0, 0), (-216, -54)),
  ((-342, 342), (-342, 342), (342, -342)),
  ((0, 0), (216, 54), (162, -216)),
  ((216, 54), (-162, 216), (0, 0)),
  ((342, 0), (0, 0), (-684, 342)),
  ((684, -342), (342, 0), (0, 0)),
  ((0, 0), (216, 54), (-162, 216)),
  ((342, -342), (-342, 342), (-342, 342)),
  ((-342, 342), (-342, 342), (-342, 342)),
  ((162, -216), (0, 0), (-216, -54)),
  ((-342, 342), (342, -342), (342, -342)),
  ((0, 0), (-216, -54), (162, -216)),
  ((342, 0), (0, 0), (684, -342)),
  ((-162, 216), (0, 0), (216, 54)),
  ((0, 0), (684, -342), (342, 0)),
  ((342, -342), (-342, 342), (342, -342)),
  ((-216, -54), (-162, 216), (0, 0)),
  ((-684, 342), (342, 0), (0, 0)),
  ((-342, 0), (0, 0), (-684, 342)),
  ((342, -342), (342, -342), (342, -342)),
  ((-684, 342), (-342, 0), (0, 0)),
  ((216, 54), (162, -216), (0, 0)),
  ((684, -342), (-342, 0), (0, 0)),
  ((162, -216), (0, 0), (216, 54)),
  ((-342, 342), (342, -342), (-342, 342)),
  ((-216, -54), (162, -216), (0, 0)),
  ((-342, 0), (0, 0), (684, -342)),
  ((342, -342), (342, -342), (-342, 342)),
  ((0, 0), (-684, 342), (342, 0)),
  ((0, 0), (-216, -54), (-162, 216))]
/-- **The 32 poles.** `pkP i` is the pole `r2 a / b` of `TI`'s face plane `a · x ≤ b` (plane `i`) in the midsphere. -/
theorem pk_poles : ∀ i, zvSmul (tiB i) (pkP i) = zvSmul r2 (tiA i) := by decide +kernel

/-- pk: each face's corners in cyclic order, the face across each edge and the edge multiple (cover certificate) -/
def pkFanL : Fin 60 → List (Fin 32) := ![[18, 20, 28], [20, 27, 28], [9, 19, 18], [17, 18, 19], [22, 29, 27], [21, 22, 27], [0, 2, 12], [15, 30, 26], [1, 3, 2], [10, 16, 15], [17, 20, 18], [9, 18, 28], [20, 21, 27], [27, 29, 28], [22, 31, 29], [13, 22, 21], [8, 19, 9], [4, 17, 19], [26, 30, 31], [0, 12, 13], [0, 1, 2], [15, 16, 30], [8, 16, 10], [1, 4, 3], [2, 3, 6], [10, 15, 14], [2, 6, 12], [14, 15, 26], [22, 24, 31], [13, 24, 22], [7, 19, 8], [4, 19, 7], [11, 20, 17], [9, 28, 25], [11, 21, 20], [25, 28, 29], [29, 31, 30], [0, 13, 21], [0, 11, 1], [16, 25, 30], [8, 9, 16], [1, 17, 4], [24, 26, 31], [12, 24, 13], [7, 8, 10], [3, 4, 7], [3, 5, 6], [5, 10, 14], [6, 23, 12], [14, 26, 23], [0, 21, 11], [25, 29, 30], [1, 11, 17], [9, 25, 16], [5, 7, 10], [3, 7, 5], [23, 26, 24], [12, 23, 24], [5, 14, 6], [6, 14, 23]]
def pkFanGL : Fin 60 → List (Fin 60) := ![[10, 1, 11], [12, 13, 0], [16, 3, 11], [10, 2, 17], [14, 13, 5], [15, 4, 12], [20, 26, 19], [21, 18, 27], [23, 24, 20], [22, 21, 25], [32, 0, 3], [2, 0, 33], [34, 5, 1], [4, 35, 1], [28, 36, 4], [29, 5, 37], [30, 2, 40], [41, 3, 31], [7, 36, 42], [6, 43, 37], [38, 8, 6], [9, 39, 7], [40, 9, 44], [41, 45, 8], [8, 46, 26], [9, 27, 47], [24, 48, 6], [25, 7, 49], [29, 42, 14], [43, 28, 15], [31, 16, 44], [17, 30, 45], [34, 10, 52], [11, 35, 53], [50, 12, 32], [33, 13, 51], [14, 18, 51], [19, 15, 50], [50, 52, 20], [53, 51, 21], [16, 53, 22], [52, 17, 23], [56, 18, 28], [57, 29, 19], [30, 22, 54], [23, 31, 55], [55, 58, 24], [54, 25, 58], [59, 57, 26], [27, 56, 59], [37, 34, 38], [35, 36, 39], [38, 32, 41], [33, 39, 40], [55, 44, 47], [45, 54, 46], [49, 42, 57], [48, 56, 43], [47, 59, 46], [58, 49, 48]]
def pkFanML : Fin 60 → List ZP := ![[(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-19, 19), (-9, 12), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)], [(-9, 12), (-19, 19), (-9, 12)], [(-9, 12), (-9, 12), (-19, 19)], [(-9, 12), (-19, 19), (-9, 12)], [(-19, 19), (-9, 12), (-9, 12)]]
def pkFanG (j : Fin 60) (k : ℕ) : Fin 60 := (pkFanGL j).getD k 0
def pkFanM (j : Fin 60) (k : ℕ) : ZP := (pkFanML j).getD k (0, 0)

set_option maxHeartbeats 0 in
/-- pk: the cover certificate, checked by the kernel. -/
theorem pk_cover : HullFan.ZCover pkA pkB pkP pkFanL pkFanG pkFanM 2166 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel

set_option maxHeartbeats 0 in
/-- The pentakis dodecahedron is both the hull of the 32 poles and the solid of the 60 planes `tiP j · x ≤ r2`. -/
theorem pk_two : faceSolid pkA pkB = cornerSolid pkP :=
  HullFan.faceSolid_eq_cornerSolid_cover pk_cover (by decide +kernel) (q := 0) (q' := 16) (by decide +kernel)

/-- **The canonical pentakis dodecahedron**: the polar of `TI` in its midsphere is the hull of the 32 poles. -/
theorem pk_polar : polarIn (ev r2) (cornerSolid tiP) = cornerSolid pkP := by
  rw [polarIn_cornerSolid]; exact pk_two

/-- And its polar in the same sphere is `TI`. -/
theorem pk_polar_ti : polarIn (ev r2) (cornerSolid pkP) = cornerSolid tiP := by
  rw [polarIn_cornerSolid, ← ti_two]
  refine faceSolid_eq_of_match id ?_ (fun j => ⟨j, rfl⟩)
  decide +kernel

/-- Corners of `TI` on its face plane `i`. -/
def tiOn (i : Fin 32) : ℕ := ((List.finRange 60).filter fun j => decide (zvDot (tiA i) (tiP j) = tiB i)).length

/-- Face planes of the pentakis dodecahedron through its corner `i` (`tiP j · x = r2`). -/
def pkDeg (i : Fin 32) : ℕ := ((List.finRange 60).filter fun j => decide (zvDot (tiP j) (pkP i) = r2)).length

/-- The pole of a pentagon lies on five face planes of the pentakis dodecahedron, the pole of a hexagon on six. -/
theorem pk_deg_eq : ∀ i, pkDeg i = tiOn i := by decide +kernel

/-- **12 five-fold and 20 three-fold corners.** -/
theorem pk_degrees : (∀ i, pkDeg i = 5 ∨ pkDeg i = 6) ∧
    ((List.finRange 32).filter fun i => decide (pkDeg i = 5)).length = 12 ∧
    ((List.finRange 32).filter fun i => decide (pkDeg i = 6)).length = 20 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The three-fold corners of the canonical pentakis dodecahedron. -/
def apices : Set ZV := {v | ∃ i, pkDeg i = 6 ∧ pkP i = v}

theorem apex_check1 : ∀ j, (∀ k, tiP k ≠ hP j) → ∃ i, pkP i = hP j ∧ pkDeg i = 6 := by decide +kernel

theorem apex_check2 : ∀ i, pkDeg i = 6 → ∃ j, hP j = pkP i ∧ ∀ k, tiP k ≠ pkP i := by decide +kernel

theorem ti_in_h : ∀ k, ∃ j, hP j = tiP k := by decide +kernel

/-- **The Shield apices.** The corners of `H` that are not corners of `TI` are exactly the three-fold corners of the
canonical pentakis dodecahedron. -/
theorem shield_apices : {v | ∃ j, hP j = v ∧ ∀ k, tiP k ≠ v} = apices := by
  ext v
  constructor
  · rintro ⟨j, rfl, hj⟩
    obtain ⟨i, h1, h2⟩ := apex_check1 j hj
    exact ⟨i, h2, h1⟩
  · rintro ⟨i, hi, rfl⟩
    exact apex_check2 i hi

/-- There are 20 of them. -/
theorem apex_count : ((List.finRange 80).filter fun j => (List.finRange 60).all fun k => decide (tiP k ≠ hP j)).length =
    20 := by
  decide +kernel

/-- **`H`'s corners are `TI`'s 60 corners and the 20 apices.** -/
theorem h_corners : Set.range hP = Set.range tiP ∪ apices := by
  rw [← shield_apices]
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    by_cases h : ∀ k, tiP k ≠ hP j
    · exact Or.inr ⟨j, rfl, h⟩
    · simp only [not_forall, not_not] at h
      obtain ⟨k, hk⟩ := h
      exact Or.inl ⟨k, hk⟩
  · rintro (⟨k, rfl⟩ | ⟨j, rfl, -⟩)
    · obtain ⟨j, hj⟩ := ti_in_h k
      exact ⟨j, hj⟩
    · exact ⟨j, rfl⟩

/-- **`H` is the convex hull of `TI` and the 20 apices.** -/
theorem h_hull : cornerSolid hP = convexHull ℝ (evV '' (Set.range tiP ∪ apices)) := by
  rw [← h_corners, ← Set.range_comp]
  rfl

/-- `TI`'s 12 pentagon planes. -/
def pent : Fin 12 → Fin 32 := ![2, 4, 5, 8, 11, 13, 15, 18, 23, 25, 27, 31]

def pentA (k : Fin 12) : ZV := tiA (pent k)
def pentB (k : Fin 12) : ZP := tiB (pent k)

/-- The pentagon planes are exactly `TI`'s face planes with five corners. -/
theorem pent_ok : ∀ i, tiOn i = 5 ↔ ∃ k, pent k = i := by decide +kernel

/-- `jtI`'s 90 planes followed by the 12 pentagon planes. -/
def cA : Fin 102 → ZV := Fin.append jtiA pentA
def cB : Fin 102 → ZP := Fin.append jtiB pentB

lemma faceSolid_c : faceSolid cA cB = faceSolid jtiA jtiB ∩ faceSolid pentA pentB := by
  ext x
  simp only [faceSolid, mem_setOf_eq, mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [cA, cB, Fin.append_left] using h (Fin.castAdd 12 i),
      fun k => by simpa only [cA, cB, Fin.append_right] using h (Fin.natAdd 90 k)⟩
  · rintro ⟨h1, h2⟩ k
    refine Fin.addCases (m := 90) (n := 12) (motive := fun k => fLin (cA k) x ≤ ev (cB k)) (fun i => ?_) (fun i => ?_) k
    · simpa only [cA, cB, Fin.append_left] using h1 i
    · simpa only [cA, cB, Fin.append_right] using h2 i

/-- Plane `k` of `H` is plane `sigH k` of the list `cA`, `cB`. -/
def sigH : Fin 102 → Fin 102 := ![14, 15, 16, 19, 20, 21, 57, 80, 29, 31, 32, 33, 64, 63, 2, 81, 61, 77, 0, 35, 41, 54, 4, 3, 69, 84, 83, 66, 59, 28, 86, 85, 74, 71, 25, 34, 36, 7, 8, 22, 11, 12, 75, 89, 43, 45, 39, 44, 55, 52, 49, 50, 82, 58, 23, 10, 73, 87, 26, 17, 97, 78, 40, 90, 1, 67, 60, 27, 13, 37, 46, 99, 6, 65, 91, 92, 68, 30, 72, 79, 95, 53, 47, 93, 9, 96, 24, 88, 42, 38, 100, 51, 48, 94, 5, 70, 56, 62, 76, 101, 18, 98]

/-- **The face planes of `H` are `jtI`'s 90 and `TI`'s 12 pentagon planes: `H` is `jtI` cut by the pentagon planes.** -/
theorem h_planes : cornerSolid hP = cornerSolid jtiP ∩ faceSolid pentA pentB := by
  rw [← h_two, ← jti_two, ← faceSolid_c]
  exact faceSolid_eq_of_match sigH (by decide +kernel) (by decide)

/-- **The one-to-one match of the plane lists behind `h_planes`**: plane `k` of `H` bounds the same half-space as plane
`sigH k` of the list `cA`, `cB` (`jtI`'s 90 planes, then `TI`'s 12 pentagon planes), and `sigH` is one to one and onto. -/
theorem planes_match : (∀ k (x : Fin 3 → ℝ), fLin (hA k) x ≤ ev (hB k) ↔ fLin (cA (sigH k)) x ≤ ev (cB (sigH k))) ∧
    (∀ k l, sigH k = sigH l → k = l) ∧ (∀ j, ∃ k, sigH k = j) := by
  have h : ∀ k, crossB (hA k) (hB k) (cA (sigH k)) (cB (sigH k)) = true := by decide +kernel
  exact ⟨fun k x => (half_iff_of_cross (h k) x).symm, by decide +kernel, by decide +kernel⟩

/-- **The pentagon plane that cuts off each five-fold pole**: a five-fold corner `pkP i` of the pentakis dodecahedron is
the pole of the pentagon plane `pent k = i` of `TI`, and lies strictly beyond that plane. -/
theorem pk5_plane : ∀ i, pkDeg i = 5 → ∃ k, pent k = i ∧ ev (pentB k) < fLin (pentA k) (evV (pkP i)) := by
  have hk : ∀ i, pkDeg i = 5 → ∃ k, pent k = i ∧ zpPos (zpSub (zvDot (tiA i) (pkP i)) (tiB i)) = true := by
    decide +kernel
  intro i hi
  obtain ⟨k, rfl, hp⟩ := hk i hi
  refine ⟨k, rfl, ?_⟩
  have h2 := ev_pos hp
  simp only [pentA, pentB, fLin_evV]
  rw [ev_sub] at h2
  linarith

/-- **The 12 five-fold corners of the pentakis dodecahedron are cut off**: each lies beyond its own pentagon plane. -/
theorem pk5_cut : ∀ i, pkDeg i = 5 → evV (pkP i) ∉ cornerSolid hP := by
  have hk : ∀ i, pkDeg i = 5 → ∃ k, pent k = i ∧ zpPos (zpSub (zvDot (tiA i) (pkP i)) (tiB i)) = true := by
    decide +kernel
  intro i hi hmem
  obtain ⟨k, rfl, hp⟩ := hk i hi
  rw [h_planes] at hmem
  have h1 := hmem.2 k
  have h2 := ev_pos hp
  simp only [pentA, pentB, fLin_evV] at h1
  rw [ev_sub] at h2
  linarith

end Grp7.Rec016b
