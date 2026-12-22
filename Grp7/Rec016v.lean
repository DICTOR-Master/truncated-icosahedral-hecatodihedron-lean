module

public import Grp7.Rec016

@[expose] public section

/-!
# Record 016 (The DICTO Truncated-Icosahedral Hecatodihedron `H`, §2): the volume, in the space of `Grp7`

`Rec016.volume_unit` gives the volume of `H` as a solid of the Dehn library's Euclidean space. Here the same value for
`H` as a set of `Fin 3 → ℝ` (the hull of its corners, `cornerSolid hP`), scaled to the paper's units:
`(189√5 − 365)/4` ≈ 14.4042 (`volume_paper`). The carrier `toR3` is measure preserving
(`EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`).

With Claude (Anthropic).
-/

namespace Grp7.Rec016v

open Set DictoHeptahedraProof DictoNesting MeasureTheory DehnCanon.Library
open scoped Pointwise

/-- The Euclidean solid is the preimage of `H` under the measurable equivalence to `Fin 3 → ℝ`. -/
lemma sol_eq : sol (nR hA) (bR hB) = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' faceSolid hA hB := by
  ext y
  obtain ⟨x, rfl⟩ := toR3_surj y
  rw [mem_sol_iff]
  rfl

lemma volume_faceSolid : volume (faceSolid hA hB) = ENNReal.ofReal (ev (-9849304512, 6720283584) / 6) := by
  rw [← VolH.volume_eq, sol_eq,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv]

/-- **The volume of `H`** in the paper's units: `(189√5 − 365)/4` ≈ 14.4042. -/
theorem volume_paper : volume ((1 / 228 : ℝ) • cornerSolid hP) = ENNReal.ofReal ((189 * Real.sqrt 5 - 365) / 4) := by
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, ← h_two, volume_faceSolid, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by norm_num)]
  simp only [ev, gold]; push_cast; ring

end Grp7.Rec016v
