module

public import DictoNesting.Hull
public import DictoNesting.HullFan

@[expose] public section

/-!
# The golden cycle in Lean: the station I·φ³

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

/-- ip3: corners -/
def ip3P : Fin 12 → ZV := ![((-114, -228), (-114, -114), (0, 0)),
  ((-114, -228), (114, 114), (0, 0)),
  ((-114, -114), (0, 0), (-114, -228)),
  ((-114, -114), (0, 0), (114, 228)),
  ((0, 0), (-114, -228), (-114, -114)),
  ((0, 0), (-114, -228), (114, 114)),
  ((0, 0), (114, 228), (-114, -114)),
  ((0, 0), (114, 228), (114, 114)),
  ((114, 114), (0, 0), (-114, -228)),
  ((114, 114), (0, 0), (114, 228)),
  ((114, 228), (-114, -114), (0, 0)),
  ((114, 228), (114, 114), (0, 0))]
/-- ip3: face normals -/
def ip3A : Fin 20 → ZV := ![((-51984, -77976), (-51984, -77976), (51984, 77976)),
  ((51984, 77976), (-51984, -77976), (51984, 77976)),
  ((0, 0), (-25992, -51984), (77976, 129960)),
  ((0, 0), (25992, 51984), (-77976, -129960)),
  ((-77976, -129960), (0, 0), (25992, 51984)),
  ((-51984, -77976), (51984, 77976), (-51984, -77976)),
  ((-77976, -129960), (0, 0), (-25992, -51984)),
  ((-51984, -77976), (-51984, -77976), (-51984, -77976)),
  ((-25992, -51984), (-77976, -129960), (0, 0)),
  ((25992, 51984), (-77976, -129960), (0, 0)),
  ((0, 0), (-25992, -51984), (-77976, -129960)),
  ((51984, 77976), (-51984, -77976), (-51984, -77976)),
  ((77976, 129960), (0, 0), (-25992, -51984)),
  ((77976, 129960), (0, 0), (25992, 51984)),
  ((51984, 77976), (51984, 77976), (-51984, -77976)),
  ((-25992, -51984), (77976, 129960), (0, 0)),
  ((0, 0), (25992, 51984), (77976, 129960)),
  ((-51984, -77976), (51984, 77976), (51984, 77976)),
  ((51984, 77976), (51984, 77976), (51984, 77976)),
  ((25992, 51984), (77976, 129960), (0, 0))]
/-- ip3: face offsets -/
def ip3B : Fin 20 → ZP := ![(38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848), (38520144, 62224848)]
/-- ip3: each face's corners in cyclic order, the face across each edge and the edge multiple (cover certificate) -/
def ip3FanL : Fin 20 → List (Fin 12) := ![[0, 5, 3], [5, 10, 9], [3, 5, 9], [2, 6, 8], [0, 3, 1], [1, 6, 2], [0, 1, 2], [0, 2, 4], [0, 4, 5], [4, 10, 5], [2, 8, 4], [4, 8, 10], [8, 11, 10], [9, 10, 11], [6, 11, 8], [1, 7, 6], [3, 9, 7], [1, 3, 7], [7, 9, 11], [6, 7, 11]]
def ip3FanGL : Fin 20 → List (Fin 20) := ![[8, 2, 4], [9, 13, 2], [0, 1, 16], [5, 14, 10], [0, 17, 6], [15, 3, 6], [4, 5, 7], [6, 10, 8], [7, 9, 0], [11, 1, 8], [3, 11, 7], [10, 12, 9], [14, 13, 11], [1, 12, 18], [19, 12, 3], [17, 19, 5], [2, 18, 17], [4, 16, 15], [16, 13, 19], [15, 18, 14]]
def ip3FanML : Fin 20 → List ZP := ![[(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)], [(13, -8), (13, -8), (13, -8)]]
def ip3FanG (j : Fin 20) (k : ℕ) : Fin 20 := (ip3FanGL j).getD k 0
def ip3FanM (j : Fin 20) (k : ℕ) : ZP := (ip3FanML j).getD k (0, 0)

set_option maxHeartbeats 0 in
/-- ip3: the cover certificate, checked by the kernel. -/
theorem ip3_cover : HullFan.ZCover ip3A ip3B ip3P ip3FanL ip3FanG ip3FanM 5926176 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel

set_option maxHeartbeats 0 in
/-- I·φ³: the hull of its corners is the solid of its face planes. -/
theorem ip3_two : faceSolid ip3A ip3B = cornerSolid ip3P :=
  HullFan.faceSolid_eq_cornerSolid_cover ip3_cover (by decide +kernel) (q := 0) (q' := 11) (by decide +kernel)

end DictoNesting
