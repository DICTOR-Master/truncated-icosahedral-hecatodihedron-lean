module

public import DictoNesting.Hull
public import DictoNesting.HullFan

@[expose] public section

/-!
# The golden cycle in Lean: the station I

Stations of the fourteen-station cycle (Vajrayana #35, The Golden Cycle): I, D', ID, O, rTI, TI, H, jtI, RT, M, I·φ³. Corners exact in `ℚ(√5)` (study
2026-10-16-progenitors, `export_exact_stations.py`), scaled by one common integer (228) into `ℤ[φ]` (`scripts/cycle_lean.py`).
Each station is proved to be both the hull of its corners and the solid of its face planes. Each step `P ⊂ Q` is proved as
solids, with the exact number of corner–face contacts and the control `Q ⊄ P`. Three stations are not here: the Cleo star
(not convex), the Keystone and the Dancing Sun (not in `ℚ(√5)`); the steps through them appear as the direct steps
I ⊂ D′, D′ ⊂ ID and O ⊂ rTI.

With Claude (Anthropic).
-/

namespace DictoNesting

open DictoHeptahedraProof

/-- ico: corners -/
def icoP : Fin 12 → ZV := ![((-114, 0), (-114, 114), (0, 0)),
  ((-114, 0), (114, -114), (0, 0)),
  ((-114, 114), (0, 0), (-114, 0)),
  ((-114, 114), (0, 0), (114, 0)),
  ((0, 0), (-114, 0), (-114, 114)),
  ((0, 0), (-114, 0), (114, -114)),
  ((0, 0), (114, 0), (-114, 114)),
  ((0, 0), (114, 0), (114, -114)),
  ((114, -114), (0, 0), (-114, 0)),
  ((114, -114), (0, 0), (114, 0)),
  ((114, 0), (-114, 114), (0, 0)),
  ((114, 0), (114, -114), (0, 0))]
/-- ico: face normals -/
def icoA : Fin 20 → ZV := ![((-25992, 25992), (0, 0), (77976, -51984)),
  ((25992, -25992), (0, 0), (77976, -51984)),
  ((-51984, 25992), (51984, -25992), (51984, -25992)),
  ((25992, -25992), (0, 0), (-77976, 51984)),
  ((-51984, 25992), (-51984, 25992), (51984, -25992)),
  ((51984, -25992), (51984, -25992), (-51984, 25992)),
  ((77976, -51984), (-25992, 25992), (0, 0)),
  ((-77976, 51984), (-25992, 25992), (0, 0)),
  ((0, 0), (-77976, 51984), (25992, -25992)),
  ((-51984, 25992), (51984, -25992), (-51984, 25992)),
  ((77976, -51984), (25992, -25992), (0, 0)),
  ((-77976, 51984), (25992, -25992), (0, 0)),
  ((51984, -25992), (-51984, 25992), (-51984, 25992)),
  ((-51984, 25992), (-51984, 25992), (-51984, 25992)),
  ((0, 0), (77976, -51984), (25992, -25992)),
  ((51984, -25992), (51984, -25992), (51984, -25992)),
  ((-25992, 25992), (0, 0), (-77976, 51984)),
  ((51984, -25992), (-51984, 25992), (51984, -25992)),
  ((0, 0), (-77976, 51984), (-25992, 25992)),
  ((0, 0), (77976, -51984), (-25992, 25992))]
/-- ico: face offsets -/
def icoB : Fin 20 → ZP := ![(-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088), (-2963088, 2963088)]
/-- ico: each face's corners in cyclic order, the face across each edge and the edge multiple (cover certificate) -/
def icoFanL : Fin 20 → List (Fin 12) := ![[2, 10, 11], [0, 8, 1], [0, 9, 6], [0, 1, 9], [1, 4, 9], [2, 7, 10], [0, 6, 7], [6, 10, 7], [2, 8, 7], [0, 7, 8], [1, 5, 4], [4, 5, 11], [2, 11, 5], [1, 8, 5], [2, 5, 8], [3, 10, 6], [3, 11, 10], [3, 4, 11], [3, 6, 9], [3, 9, 4]]
def icoFanGL : Fin 20 → List (Fin 20) := ![[5, 16, 12], [9, 13, 3], [3, 18, 6], [1, 4, 2], [10, 19, 3], [8, 7, 0], [2, 7, 9], [15, 5, 6], [14, 9, 5], [6, 8, 1], [13, 11, 4], [10, 12, 17], [0, 11, 14], [1, 14, 10], [12, 13, 8], [16, 7, 18], [17, 0, 15], [19, 11, 16], [15, 2, 19], [18, 4, 17]]
def icoFanML : Fin 20 → List ZP := ![[(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)], [(1, 2), (1, 2), (1, 2)]]
def icoFanG (j : Fin 20) (k : ℕ) : Fin 20 := (icoFanGL j).getD k 0
def icoFanM (j : Fin 20) (k : ℕ) : ZP := (icoFanML j).getD k (0, 0)

set_option maxHeartbeats 0 in
/-- ico: the cover certificate, checked by the kernel. -/
theorem ico_cover : HullFan.ZCover icoA icoB icoP icoFanL icoFanG icoFanM 5926176 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel

set_option maxHeartbeats 0 in
/-- I: the hull of its corners is the solid of its face planes. -/
theorem ico_two : faceSolid icoA icoB = cornerSolid icoP :=
  HullFan.faceSolid_eq_cornerSolid_cover ico_cover (by decide +kernel) (q := 0) (q' := 11) (by decide +kernel)

end DictoNesting
