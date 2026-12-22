module

public import DictoNesting.Hull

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
def dpW0 : List ℕ := unpack 33 40 [333789489629151094140114045100067699568151223201357066737519] ++ unpackChunk 33 15 18278401197270402914818
def dpW1 : List ℕ := unpack 33 40 [2083636866375419669716531430596439077842989561164498531421728] ++ unpackChunk 33 5 12591294
def dpW2 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 36 1455759608097415304526908514040462876243696151592705022
def dpW3 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 28 276001453845667996369958383547425987770
def dpW4 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 21 21112143743766437099280537392842
def dpW5 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 15 110485140477577406117
def dpW6 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 10 433317181606061
def dpW7 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 6 355054701
def dpW8 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 3 30867
def dpW9 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 1 24
def dpW10 : List ℕ := unpack 33 40 []
def dpW11 : List ℕ := unpack 33 40 []
/-- dp: row certificates -/
def dpW : Fin 12 → List ℕ := ![dpW0, dpW1, dpW2, dpW3, dpW4, dpW5, dpW6, dpW7, dpW8, dpW9, dpW10, dpW11]
theorem dp_row0 : rowB dpA dpB dpP 0 (dpW 0) = true := by decide +kernel
theorem dp_row1 : rowB dpA dpB dpP 1 (dpW 1) = true := by decide +kernel
theorem dp_row2 : rowB dpA dpB dpP 2 (dpW 2) = true := by decide +kernel
theorem dp_row3 : rowB dpA dpB dpP 3 (dpW 3) = true := by decide +kernel
theorem dp_row4 : rowB dpA dpB dpP 4 (dpW 4) = true := by decide +kernel
theorem dp_row5 : rowB dpA dpB dpP 5 (dpW 5) = true := by decide +kernel
theorem dp_row6 : rowB dpA dpB dpP 6 (dpW 6) = true := by decide +kernel
theorem dp_row7 : rowB dpA dpB dpP 7 (dpW 7) = true := by decide +kernel
theorem dp_row8 : rowB dpA dpB dpP 8 (dpW 8) = true := by decide +kernel
theorem dp_row9 : rowB dpA dpB dpP 9 (dpW 9) = true := by decide +kernel
theorem dp_row10 : rowB dpA dpB dpP 10 (dpW 10) = true := by decide +kernel
theorem dp_row11 : rowB dpA dpB dpP 11 (dpW 11) = true := by decide +kernel
theorem dp_rows : ∀ i, rowB dpA dpB dpP i (dpW i) = true := by
  intro i; fin_cases i
  exacts [dp_row0, dp_row1, dp_row2, dp_row3, dp_row4, dp_row5, dp_row6, dp_row7, dp_row8, dp_row9, dp_row10, dp_row11]
/-- dp: bound certificate (three face planes per direction ±e_r) -/
def dpC : Fin 6 → Fin 12 × Fin 12 × Fin 12 := ![(0, 4, 10), (0, 1, 2), (0, 4, 11), (0, 2, 3), (0, 1, 10), (0, 1, 4)]

set_option maxHeartbeats 0 in
/-- D': the hull of its corners is the solid of its face planes. -/
theorem dp_two : faceSolid dpA dpB = cornerSolid dpP :=
  faceSolid_eq_cornerSolid_rows (c := dpC) (W := dpW) (by decide +kernel) dp_rows (by decide +kernel)

end DictoNesting
