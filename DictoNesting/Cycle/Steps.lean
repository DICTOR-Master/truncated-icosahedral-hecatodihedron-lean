module

public import DictoNesting.Cycle.St_ico
public import DictoNesting.Cycle.St_dp
public import DictoNesting.Cycle.St_id
public import DictoNesting.Cycle.St_o
public import DictoNesting.Cycle.St_rti
public import DictoNesting.Cycle.St_ti
public import DictoNesting.Cycle.St_h
public import DictoNesting.Cycle.St_jti
public import DictoNesting.Cycle.St_rt
public import DictoNesting.Cycle.St_m
public import DictoNesting.Cycle.St_ip3

@[expose] public section

/-!
# The golden cycle in Lean: every convex station in `ℚ(√5)`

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

/-- **I ⊂ D'**, as solids (the cycle passes through the Cleo star between them). -/
theorem ico_subset_dp : cornerSolid icoP ⊆ cornerSolid dpP := by
  rw [← dp_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- I ⊂ D': 0 corner–face contacts (loose). -/
theorem ico_dp_contacts : contactCount dpA dpB icoP = 0 := by decide +kernel

/-- Control: D' is not inside I. -/
theorem dp_not_subset_ico : insideB icoA icoB dpP = false := by decide +kernel

/-- **D' ⊂ ID**, as solids (the cycle passes through the Keystone between them). -/
theorem dp_subset_id : cornerSolid dpP ⊆ cornerSolid idP := by
  rw [← id_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- D' ⊂ ID: 0 corner–face contacts (loose). -/
theorem dp_id_contacts : contactCount idA idB dpP = 0 := by decide +kernel

/-- Control: ID is not inside D'. -/
theorem id_not_subset_dp : insideB dpA dpB idP = false := by decide +kernel

/-- **ID ⊂ O**, as solids. -/
theorem id_subset_o : cornerSolid idP ⊆ cornerSolid oP := by
  rw [← o_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- ID ⊂ O: 120 corner–face contacts (touching). -/
theorem id_o_contacts : contactCount oA oB idP = 120 := by decide +kernel

/-- Control: O is not inside ID. -/
theorem o_not_subset_id : insideB idA idB oP = false := by decide +kernel

/-- **O ⊂ rTI**, as solids (the cycle passes through the Dancing Sun between them). -/
theorem o_subset_rti : cornerSolid oP ⊆ cornerSolid rtiP := by
  rw [← rti_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- O ⊂ rTI: 0 corner–face contacts (loose). -/
theorem o_rti_contacts : contactCount rtiA rtiB oP = 0 := by decide +kernel

/-- Control: rTI is not inside O. -/
theorem rti_not_subset_o : insideB oA oB rtiP = false := by decide +kernel

/-- **rTI ⊂ TI**, as solids. -/
theorem rti_subset_ti : cornerSolid rtiP ⊆ cornerSolid tiP := by
  rw [← ti_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- rTI ⊂ TI: 180 corner–face contacts (touching). -/
theorem rti_ti_contacts : contactCount tiA tiB rtiP = 180 := by decide +kernel

/-- Control: TI is not inside rTI. -/
theorem ti_not_subset_rti : insideB rtiA rtiB tiP = false := by decide +kernel

/-- **TI ⊂ H**, as solids. -/
theorem ti_subset_h : cornerSolid tiP ⊆ cornerSolid hP := by
  rw [← h_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- TI ⊂ H: 240 corner–face contacts (touching). -/
theorem ti_h_contacts : contactCount hA hB tiP = 240 := by decide +kernel

/-- Control: H is not inside TI. -/
theorem h_not_subset_ti : insideB tiA tiB hP = false := by decide +kernel

/-- **H ⊂ jtI**, as solids. -/
theorem h_subset_jti : cornerSolid hP ⊆ cornerSolid jtiP := by
  rw [← jti_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- H ⊂ jtI: 300 corner–face contacts (touching). -/
theorem h_jti_contacts : contactCount jtiA jtiB hP = 300 := by decide +kernel

/-- Control: jtI is not inside H. -/
theorem jti_not_subset_h : insideB hA hB jtiP = false := by decide +kernel

/-- **jtI ⊂ RT**, as solids. -/
theorem jti_subset_rt : cornerSolid jtiP ⊆ cornerSolid rtP := by
  rw [← rt_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- jtI ⊂ RT: 120 corner–face contacts (touching). -/
theorem jti_rt_contacts : contactCount rtA rtB jtiP = 120 := by decide +kernel

/-- Control: RT is not inside jtI. -/
theorem rt_not_subset_jti : insideB jtiA jtiB rtP = false := by decide +kernel

/-- **RT ⊂ M**, as solids. -/
theorem rt_subset_m : cornerSolid rtP ⊆ cornerSolid mP := by
  rw [← m_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- RT ⊂ M: 60 corner–face contacts (touching). -/
theorem rt_m_contacts : contactCount mA mB rtP = 60 := by decide +kernel

/-- Control: M is not inside RT. -/
theorem m_not_subset_rt : insideB rtA rtB mP = false := by decide +kernel

/-- **M ⊂ I·φ³**, as solids. -/
theorem m_subset_ip3 : cornerSolid mP ⊆ cornerSolid ip3P := by
  rw [← ip3_two]; exact cornerSolid_subset_faceSolid (by decide +kernel)

/-- M ⊂ I·φ³: 20 corner–face contacts (touching). -/
theorem m_ip3_contacts : contactCount ip3A ip3B mP = 20 := by decide +kernel

/-- Control: I·φ³ is not inside M. -/
theorem ip3_not_subset_m : insideB mA mB ip3P = false := by decide +kernel

end DictoNesting
