import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnarySideConditions21
import HigherReconstruction.HHBarUnfoldDetect

/-! Extend the exact original selected unary SDR to its tensor coalgebra
side identities. The coaugmented relative coderivation detector sees
PH and HI themselves on the very same homogeneous blocks. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

section CoalgebraArrows
variable {k A B C : Type} [Field k]

private theorem selectedLHDiagonalCoal21 (u : Letters k A →ₗ[k] Letters k B) :
    Coal (BarTriangular.diagonal u).toLinearMap := by
  unfold Coal
  apply HHBarMap.ext_word
  intro w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, BarTriangular.diagonal_word]
  rw [deconcat_product, deconcat_word, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,r⟩ _
  rw [Function.comp_apply, TensorProduct.map_tmul]
  simp only [AlgHom.toLinearMap_apply, BarTriangular.diagonal_word] <;> rfl

private theorem selectedLHRelativePost21
    {F G H : Words k A →ₗ[k] Words k B} {P : Words k B →ₗ[k] Words k C}
    (h : Relative F G H) (p : Coal P) :
    Relative (P.comp F) (P.comp G) (P.comp H) := by
  unfold Relative at h ⊢
  unfold Coal at p
  rw [← LinearMap.comp_assoc, p, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc,
    LinearMap.comp_add, ← TensorProduct.map_comp, ← TensorProduct.map_comp]

private theorem selectedLHRelativePre21
    {F G H : Words k B →ₗ[k] Words k C} {I : Words k A →ₗ[k] Words k B}
    (h : Relative F G H) (i : Coal I) :
    Relative (F.comp I) (G.comp I) (H.comp I) := by
  unfold Relative at h ⊢
  unfold Coal at i
  rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, i, ← LinearMap.comp_assoc,
    LinearMap.add_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
end CoalgebraArrows

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

local notation "TP" => selectedLHTensorProjection21 S C
local notation "TI" => selectedLHTensorInclusion21 S C
local notation "TH" => selectedLHBarHomotopy21 S C
local notation "TK" => expand (selectedLHProjectorRows21 S C)

theorem selectedLHTensorProjection_coal21 : Coal (TP) :=
  selectedLHDiagonalCoal21 (selectedUnitSDRUnary21 S C)

theorem selectedLHTensorInclusion_coal21 : Coal (TI) :=
  selectedLHDiagonalCoal21 (selectedLHCohomologyInclusionUnary21 S C)

theorem selectedLHTensorProjection_one21 : TP 1 = 1 :=
  map_one (BarTriangular.diagonal (selectedUnitSDRUnary21 S C))

theorem selectedLHTensorInclusion_one21 : TI 1 = 1 :=
  map_one (BarTriangular.diagonal (selectedLHCohomologyInclusionUnary21 S C))

private theorem selectedLHTensorProjection_core21 :
    corestrict.comp TP = (selectedUnitSDRUnary21 S C).comp corestrict :=
  corestrict_diagonal _

private theorem selectedLHTensorInclusion_core21 :
    corestrict.comp TI = (selectedLHCohomologyInclusionUnary21 S C).comp corestrict :=
  corestrict_diagonal _

/-- The right flank in the original H is the same I ∘ P,
not merely another projector with the same image on cohomology. -/
theorem selectedLHTensorIP_sameProjector21 : (TI).comp TP = TK := by
  have cf := (selectedLHTensorProjection_coal21 S C).comp (selectedLHTensorInclusion_coal21 S C)
  have f₀ : ((TI).comp TP) 1 = 1 := by
    rw [LinearMap.comp_apply, selectedLHTensorProjection_one21, selectedLHTensorInclusion_one21]
  have k₀ : TK 1 = 1 := by
    simpa only [word_nil] using expand_empty (selectedLHProjectorRows21 S C)
  apply Characteristic.Unfold.coal_eq cf (expand_is_coalgebra _) f₀ k₀
  intro w
  have e : corestrict.comp ((TI).comp TP) = corestrict.comp TK := by
    rw [← LinearMap.comp_assoc, selectedLHTensorInclusion_core21, LinearMap.comp_assoc,
      selectedLHTensorProjection_core21, ← LinearMap.comp_assoc,
      selectedLHNativeUnaryIP21, selectedLHBarProjector_core21]
  exact LinearMap.congr_fun e (word w)

theorem selectedLHTensorPH_zero21 : (TP).comp TH = 0 := by
  have rel := selectedLHRelativePost21 (selectedLHBarHomotopy_relative21 S C)
    (selectedLHTensorProjection_coal21 S C)
  have k₀ : TK 1 = 1 := by
    simpa only [word_nil] using expand_empty (selectedLHProjectorRows21 S C)
  apply rel.detect
  · rw [LinearMap.comp_apply, k₀, selectedLHTensorProjection_one21]
  · rw [LinearMap.comp_apply, parity_one, selectedLHTensorProjection_one21]
  · rw [← LinearMap.comp_assoc, selectedLHTensorProjection_core21, LinearMap.comp_assoc,
      selectedLHBarHomotopy_unaryCore21, ← LinearMap.comp_assoc,
      selectedLHNativeUnaryPH21, LinearMap.zero_comp]

theorem selectedLHTensorHI_zero21 : (TH).comp TI = 0 := by
  have rel := selectedLHRelativePre21 (selectedLHBarHomotopy_relative21 S C)
    (selectedLHTensorInclusion_coal21 S C)
  have k₀ : TK 1 = 1 := by
    simpa only [word_nil] using expand_empty (selectedLHProjectorRows21 S C)
  apply rel.detect
  · rw [LinearMap.comp_apply, selectedLHTensorInclusion_one21, k₀]
  · rw [LinearMap.comp_apply, selectedLHTensorInclusion_one21, parity_one]
  · rw [← LinearMap.comp_assoc, selectedLHBarHomotopy_unaryCore21, LinearMap.comp_assoc,
      selectedLHTensorInclusion_core21, ← LinearMap.comp_assoc,
      selectedLHNativeUnaryHI21, LinearMap.zero_comp]

#print axioms selectedLHTensorProjection_coal21
#print axioms selectedLHTensorInclusion_coal21
#print axioms selectedLHTensorProjection_one21
#print axioms selectedLHTensorInclusion_one21
#print axioms selectedLHTensorIP_sameProjector21
#print axioms selectedLHTensorPH_zero21
#print axioms selectedLHTensorHI_zero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
