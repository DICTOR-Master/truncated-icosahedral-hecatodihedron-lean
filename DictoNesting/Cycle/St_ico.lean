module

public import DictoNesting.Hull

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
def icoW0 : List ℕ := unpack 33 40 [34891743793360472753416777890372446088643134113051634, 1375727234258914094328650564169146165595024454314964086260157, 1032185334678899961057175527915560867186439053519959584002073, 62346931636002100615859797711644049600067990613231699715743] ++ unpackChunk 33 11 24899536001963249
def icoW1 : List ℕ := unpack 33 40 [1945828096876409128183746267534132860339816220754498202718789, 1005516576526316814779744934307801340231527521896045851559213, 1856070633676738860731258570505928661629367639032210819649415] ++ unpackChunk 33 33 12344438825676919750755473925503812539462808503447
def icoW2 : List ℕ := unpack 33 40 [343593458583711111707796010098710562447761659364420621951748, 1006448474200160802923489236826561011880567154758073892659316, 687789752067989376723422101539032584655549060679843746308740] ++ unpackChunk 33 16 1812946194746956432080227
def icoW3 : List ℕ := unpack 33 40 [515851672538014872070676824802111683008122937060496880743215, 847191461167907646907788103571319541524696761444440544336052, 5028288505492171219317802051761166775873030541670339433867873]
def icoW4 : List ℕ := unpack 33 40 [348961861925389134384727823142864929993402678859791641485192, 2058281161542425632649224791626777685812799226912581523444547] ++ unpackChunk 33 25 85615113296525319980753110922124745052
def icoW5 : List ℕ := unpack 33 40 [1547568080812175277592467171664635418278403412618323680304771, 5210675549567898363093451092318973439413602822909415918626] ++ unpackChunk 33 11 1904415496602235
def icoW6 : List ℕ := unpack 33 40 [515851672535754853580431894071066854878551865016288243996272] ++ unpackChunk 33 38 343501663585135001799470034299190287251361328485115928313
def icoW7 : List ℕ := unpack 33 40 [197216013334102156820074001428538826194598020368998479824168] ++ unpackChunk 33 26 137701812591582493551077447068824714931
def icoW8 : List ℕ := unpack 33 40 [10263422015865242859084084080387081885904111947389682487092] ++ unpackChunk 33 15 1677125529534907024
def icoW9 : List ℕ := unpack 33 40 [15617808523012276609057602754825650401980501545441242679357] ++ unpackChunk 33 5 2371947
def icoW10 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 36 388410546222657647602193626384013588795079829469930165
def icoW11 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 28 176126431718865282462583204181018011084046
def icoW12 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 21 2704097577503456381779358500007
def icoW13 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 15 3915100359072730480125
def icoW14 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 10 7046250460756
def icoW15 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 6 968600976
def icoW16 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 3 26952
def icoW17 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 1 24
def icoW18 : List ℕ := unpack 33 40 []
def icoW19 : List ℕ := unpack 33 40 []
/-- ico: row certificates -/
def icoW : Fin 20 → List ℕ := ![icoW0, icoW1, icoW2, icoW3, icoW4, icoW5, icoW6, icoW7, icoW8, icoW9, icoW10, icoW11, icoW12, icoW13, icoW14, icoW15, icoW16, icoW17, icoW18, icoW19]
theorem ico_row0 : rowB icoA icoB icoP 0 (icoW 0) = true := by decide +kernel
theorem ico_row1 : rowB icoA icoB icoP 1 (icoW 1) = true := by decide +kernel
theorem ico_row2 : rowB icoA icoB icoP 2 (icoW 2) = true := by decide +kernel
theorem ico_row3 : rowB icoA icoB icoP 3 (icoW 3) = true := by decide +kernel
theorem ico_row4 : rowB icoA icoB icoP 4 (icoW 4) = true := by decide +kernel
theorem ico_row5 : rowB icoA icoB icoP 5 (icoW 5) = true := by decide +kernel
theorem ico_row6 : rowB icoA icoB icoP 6 (icoW 6) = true := by decide +kernel
theorem ico_row7 : rowB icoA icoB icoP 7 (icoW 7) = true := by decide +kernel
theorem ico_row8 : rowB icoA icoB icoP 8 (icoW 8) = true := by decide +kernel
theorem ico_row9 : rowB icoA icoB icoP 9 (icoW 9) = true := by decide +kernel
theorem ico_row10 : rowB icoA icoB icoP 10 (icoW 10) = true := by decide +kernel
theorem ico_row11 : rowB icoA icoB icoP 11 (icoW 11) = true := by decide +kernel
theorem ico_row12 : rowB icoA icoB icoP 12 (icoW 12) = true := by decide +kernel
theorem ico_row13 : rowB icoA icoB icoP 13 (icoW 13) = true := by decide +kernel
theorem ico_row14 : rowB icoA icoB icoP 14 (icoW 14) = true := by decide +kernel
theorem ico_row15 : rowB icoA icoB icoP 15 (icoW 15) = true := by decide +kernel
theorem ico_row16 : rowB icoA icoB icoP 16 (icoW 16) = true := by decide +kernel
theorem ico_row17 : rowB icoA icoB icoP 17 (icoW 17) = true := by decide +kernel
theorem ico_row18 : rowB icoA icoB icoP 18 (icoW 18) = true := by decide +kernel
theorem ico_row19 : rowB icoA icoB icoP 19 (icoW 19) = true := by decide +kernel
theorem ico_rows : ∀ i, rowB icoA icoB icoP i (icoW i) = true := by
  intro i; fin_cases i
  exacts [ico_row0, ico_row1, ico_row2, ico_row3, ico_row4, ico_row5, ico_row6, ico_row7, ico_row8, ico_row9, ico_row10, ico_row11, ico_row12, ico_row13, ico_row14, ico_row15, ico_row16, ico_row17, ico_row18, ico_row19]
/-- ico: bound certificate (three face planes per direction ±e_r) -/
def icoC : Fin 6 → Fin 20 × Fin 20 × Fin 20 := ![(0, 2, 4), (0, 2, 13), (0, 1, 2), (0, 1, 4), (0, 2, 4), (0, 1, 2)]

set_option maxHeartbeats 0 in
/-- I: the hull of its corners is the solid of its face planes. -/
theorem ico_two : faceSolid icoA icoB = cornerSolid icoP :=
  faceSolid_eq_cornerSolid_rows (c := icoC) (W := icoW) (by decide +kernel) ico_rows (by decide +kernel)

end DictoNesting
