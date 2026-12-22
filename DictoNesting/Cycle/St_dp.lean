module

public import DictoNesting.Hull
public import DictoNesting.HullFan

@[expose] public section

/-!
# The golden cycle in Lean: the station D'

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

/-- dp: corners -/
def dpP : Fin 20 → ZV := ![((-76, -76), (0, 0), (-76, 0)),
  ((-76, -76), (0, 0), (76, 0)),
  ((-76, 0), (-76, -76), (0, 0)),
  ((-76, 0), (76, 76), (0, 0)),
  ((0, -76), (0, -76), (0, -76)),
  ((0, -76), (0, -76), (0, 76)),
  ((0, -76), (0, 76), (0, -76)),
  ((0, -76), (0, 76), (0, 76)),
  ((0, 0), (-76, 0), (-76, -76)),
  ((0, 0), (-76, 0), (76, 76)),
  ((0, 0), (76, 0), (-76, -76)),
  ((0, 0), (76, 0), (76, 76)),
  ((0, 76), (0, -76), (0, -76)),
  ((0, 76), (0, -76), (0, 76)),
  ((0, 76), (0, 76), (0, -76)),
  ((0, 76), (0, 76), (0, 76)),
  ((76, 0), (-76, -76), (0, 0)),
  ((76, 0), (76, 76), (0, 0)),
  ((76, 76), (0, 0), (-76, 0)),
  ((76, 76), (0, 0), (76, 0))]
/-- dp: face normals -/
def dpA : Fin 12 → ZV := ![((-11552, -11552), (0, -11552), (0, 0)),
  ((-11552, -11552), (0, 11552), (0, 0)),
  ((0, 0), (0, -11552), (11552, 0)),
  ((0, 0), (0, -11552), (-11552, 0)),
  ((11552, 0), (0, 0), (0, -11552)),
  ((-11552, 0), (0, 0), (0, -11552)),
  ((0, 11552), (-11552, 0), (0, 0)),
  ((0, 0), (0, 11552), (-11552, 0)),
  ((0, 11552), (11552, 0), (0, 0)),
  ((-11552, 0), (0, 0), (0, 11552)),
  ((11552, 0), (0, 0), (0, 11552)),
  ((0, 0), (0, 11552), (11552, 0))]
/-- dp: face offsets -/
def dpB : Fin 12 → ZP := ![(1755904, 2633856), (1755904, 2633856), (877952, 1755904), (877952, 1755904), (877952, 1755904), (877952, 1755904), (877952, 1755904), (877952, 1755904), (877952, 1755904), (877952, 1755904), (877952, 1755904), (877952, 1755904)]
/-- dp: each face's corners in cyclic order, the face across each edge and the edge multiple (cover certificate) -/
def dpFanL : Fin 12 → List (Fin 20) := ![[0, 4, 2, 5, 1], [0, 1, 7, 3, 6], [2, 16, 13, 9, 5], [2, 4, 8, 12, 16], [8, 10, 14, 18, 12], [0, 6, 10, 8, 4], [12, 18, 19, 13, 16], [3, 17, 14, 10, 6], [14, 17, 15, 19, 18], [1, 5, 9, 11, 7], [9, 13, 19, 15, 11], [3, 7, 11, 15, 17]]
def dpFanGL : Fin 12 → List (Fin 12) := ![[5, 3, 2, 9, 1], [0, 9, 11, 7, 5], [3, 6, 10, 9, 0], [0, 5, 4, 6, 2], [5, 7, 8, 6, 3], [1, 7, 4, 3, 0], [4, 8, 10, 2, 3], [11, 8, 4, 5, 1], [7, 11, 10, 6, 4], [0, 2, 10, 11, 1], [2, 6, 8, 11, 9], [1, 9, 10, 8, 7]]
def dpFanML : Fin 12 → List ZP := ![[(2, -1), (2, -1), (2, -1), (2, -1), (-3, 2)], [(-3, 2), (2, -1), (2, -1), (2, -1), (2, -1)], [(-1, 1), (-1, 1), (-1, 1), (-1, 1), (2, -1)], [(2, -1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)], [(-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)], [(2, -1), (-1, 1), (-1, 1), (-1, 1), (2, -1)], [(-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)], [(-1, 1), (-1, 1), (-1, 1), (-1, 1), (2, -1)], [(-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)], [(2, -1), (-1, 1), (-1, 1), (-1, 1), (2, -1)], [(-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)], [(2, -1), (-1, 1), (-1, 1), (-1, 1), (-1, 1)]]
def dpFanG (j : Fin 12) (k : ℕ) : Fin 12 := (dpFanGL j).getD k 0
def dpFanM (j : Fin 12) (k : ℕ) : ZP := (dpFanML j).getD k (0, 0)

set_option maxHeartbeats 0 in
/-- dp: the cover certificate, checked by the kernel. -/
theorem dp_cover : HullFan.ZCover dpA dpB dpP dpFanL dpFanG dpFanM 1755904 where
  nF_pos := by decide
  μd_pos := by decide
  b_pos := by decide +kernel
  m_ge := by decide +kernel
  on_face := by decide +kernel
  edge := by decide +kernel
  tri_pos := by decide +kernel

set_option maxHeartbeats 0 in
/-- D': the hull of its corners is the solid of its face planes. -/
theorem dp_two : faceSolid dpA dpB = cornerSolid dpP :=
  HullFan.faceSolid_eq_cornerSolid_cover dp_cover (by decide +kernel) (q := 0) (q' := 19) (by decide +kernel)

end DictoNesting
