module

public import DictoNesting.Hull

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
def ip3W0 : List ℕ := unpack 33 40 [860229666550333757140857347219139278800061925926938116736916, 859760741128452501910401071901173927778570082675009595590831, 344697434767731405292680072642620251280226303247134025496106, 430590164443181320340380865311477102271695927793240778] ++ unpackChunk 33 11 7755153739052313
def ip3W1 : List ℕ := unpack 33 40 [171952152453976098349593959957998646716410242646591223055484, 1547532359678848212406812607602969089013141152013620361653259, 2329079106137943413204673029982463964669702458039661693651521] ++ unpackChunk 33 33 47317181806679820969129831828045356915617630142743
def ip3W2 : List ℕ := unpack 33 40 [2750856439672236711032774206342906382278105980252679952903856, 338693778783045989890338071328224498371184608597459852357981, 5092816128944936712585277454989250275620057609882507008210955] ++ unpackChunk 33 16 331512941716163514145955
def ip3W3 : List ℕ := unpack 33 40 [1031712080473443393449493446887660185017173869460560904170547, 982213855658817307464191060630034506899131625876676375800428, 2032157203994703863197070593665222960219680666867231175528372]
def ip3W4 : List ℕ := unpack 33 40 [186971295880991193439114889730930879008729301731681221588630, 18700056113772634767872803832692660244465714136865058701] ++ unpackChunk 33 25 44850690383705305030863176751684029808
def ip3W5 : List ℕ := unpack 33 40 [688253458011172618763962657124449973390320309045162403113475, 2751283740249804439394790152959272328348930010509304230845961] ++ unpackChunk 33 11 8423684392439013
def ip3W6 : List ℕ := unpack 33 40 [667596958727450765376035453211554102290515417770265169041459] ++ unpackChunk 33 38 793994989862532287021225739100667503595433220526655607144
def ip3W7 : List ℕ := unpack 33 40 [677683931341016050746489488627852686687153695472367501197084] ++ unpackChunk 33 26 11140196889408828678748906337435178853
def ip3W8 : List ℕ := unpack 33 40 [5210709509539761849805395387556434039004585536490934729374] ++ unpackChunk 33 15 1670999133522910327
def ip3W9 : List ℕ := unpack 33 40 [166741490037194448839064561047596034118536770585540295865892] ++ unpackChunk 33 5 14304083
def ip3W10 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 36 1704768969767969108236320079447341769536656629927834244
def ip3W11 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 28 1299635736180863841137279315188861211105638
def ip3W12 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 21 75215194523557929755814652897451
def ip3W13 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 15 59060974672463219513395
def ip3W14 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 10 1491477868138684
def ip3W15 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 6 1130034472
def ip3W16 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 3 31444
def ip3W17 : List ℕ := unpack 33 40 [] ++ unpackChunk 33 1 28
def ip3W18 : List ℕ := unpack 33 40 []
def ip3W19 : List ℕ := unpack 33 40 []
/-- ip3: row certificates -/
def ip3W : Fin 20 → List ℕ := ![ip3W0, ip3W1, ip3W2, ip3W3, ip3W4, ip3W5, ip3W6, ip3W7, ip3W8, ip3W9, ip3W10, ip3W11, ip3W12, ip3W13, ip3W14, ip3W15, ip3W16, ip3W17, ip3W18, ip3W19]
theorem ip3_row0 : rowB ip3A ip3B ip3P 0 (ip3W 0) = true := by decide +kernel
theorem ip3_row1 : rowB ip3A ip3B ip3P 1 (ip3W 1) = true := by decide +kernel
theorem ip3_row2 : rowB ip3A ip3B ip3P 2 (ip3W 2) = true := by decide +kernel
theorem ip3_row3 : rowB ip3A ip3B ip3P 3 (ip3W 3) = true := by decide +kernel
theorem ip3_row4 : rowB ip3A ip3B ip3P 4 (ip3W 4) = true := by decide +kernel
theorem ip3_row5 : rowB ip3A ip3B ip3P 5 (ip3W 5) = true := by decide +kernel
theorem ip3_row6 : rowB ip3A ip3B ip3P 6 (ip3W 6) = true := by decide +kernel
theorem ip3_row7 : rowB ip3A ip3B ip3P 7 (ip3W 7) = true := by decide +kernel
theorem ip3_row8 : rowB ip3A ip3B ip3P 8 (ip3W 8) = true := by decide +kernel
theorem ip3_row9 : rowB ip3A ip3B ip3P 9 (ip3W 9) = true := by decide +kernel
theorem ip3_row10 : rowB ip3A ip3B ip3P 10 (ip3W 10) = true := by decide +kernel
theorem ip3_row11 : rowB ip3A ip3B ip3P 11 (ip3W 11) = true := by decide +kernel
theorem ip3_row12 : rowB ip3A ip3B ip3P 12 (ip3W 12) = true := by decide +kernel
theorem ip3_row13 : rowB ip3A ip3B ip3P 13 (ip3W 13) = true := by decide +kernel
theorem ip3_row14 : rowB ip3A ip3B ip3P 14 (ip3W 14) = true := by decide +kernel
theorem ip3_row15 : rowB ip3A ip3B ip3P 15 (ip3W 15) = true := by decide +kernel
theorem ip3_row16 : rowB ip3A ip3B ip3P 16 (ip3W 16) = true := by decide +kernel
theorem ip3_row17 : rowB ip3A ip3B ip3P 17 (ip3W 17) = true := by decide +kernel
theorem ip3_row18 : rowB ip3A ip3B ip3P 18 (ip3W 18) = true := by decide +kernel
theorem ip3_row19 : rowB ip3A ip3B ip3P 19 (ip3W 19) = true := by decide +kernel
theorem ip3_rows : ∀ i, rowB ip3A ip3B ip3P i (ip3W i) = true := by
  intro i; fin_cases i
  exacts [ip3_row0, ip3_row1, ip3_row2, ip3_row3, ip3_row4, ip3_row5, ip3_row6, ip3_row7, ip3_row8, ip3_row9, ip3_row10, ip3_row11, ip3_row12, ip3_row13, ip3_row14, ip3_row15, ip3_row16, ip3_row17, ip3_row18, ip3_row19]
/-- ip3: bound certificate (three face planes per direction ±e_r) -/
def ip3C : Fin 6 → Fin 20 × Fin 20 × Fin 20 := ![(0, 3, 13), (0, 2, 5), (0, 3, 16), (0, 1, 3), (0, 1, 15), (0, 1, 3)]

set_option maxHeartbeats 0 in
/-- I·φ³: the hull of its corners is the solid of its face planes. -/
theorem ip3_two : faceSolid ip3A ip3B = cornerSolid ip3P :=
  faceSolid_eq_cornerSolid_rows (c := ip3C) (W := ip3W) (by decide +kernel) ip3_rows (by decide +kernel)

end DictoNesting
