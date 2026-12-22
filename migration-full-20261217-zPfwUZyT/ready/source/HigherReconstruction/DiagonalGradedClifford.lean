import HigherReconstruction.DiagonalGradedQuantize
import HigherReconstruction.EndDiagonalTwoSymbols

/-! # Integer-graded Clifford symbols for an arbitrary mixed model -/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators DiagonalWeights
open CompletedDiagonalCliffordMap CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols
variable {R J : Type*} [CommRing R] [Fintype J]
    (u : R) (H : Module.Dual R (J → R) →ₗ[R] (J → R))

theorem symm_one : (endSymbol u H).symm 1 = 1 := by
  apply (endSymbol u H).injective
  rw [LinearEquiv.apply_symm_apply,← map_one (represent u H),endSymbol_rep]
  exact (CliffordAlgebra.changeForm_one (KoszulWick.form_change _)).symm

theorem symbol_wedge_step (v : Pair R (J → R)) (t : Ops R (J → R)) :
    endSymbol u H (generator u H v * t) =
      ExteriorAlgebra.ι R v * endSymbol u H t +
        contract (mixedBilin u H v) (endSymbol u H t) := by
  obtain ⟨x,h⟩ := (representEquiv u H).surjective t
  change represent u H x = t at h
  rw [← h,← represent_ι,← map_mul,endSymbol_rep,endSymbol_rep,KoszulWick.symbol_wedge]

theorem symm_step (v : Pair R (J → R)) (z : Ext R (Pair R (J → R))) :
    (endSymbol u H).symm (ExteriorAlgebra.ι R v * z) =
      generator u H v * (endSymbol u H).symm z -
        (endSymbol u H).symm (contract (mixedBilin u H v) z) := by
  apply (endSymbol u H).injective
  rw [LinearEquiv.apply_symm_apply,map_sub,symbol_wedge_step,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,add_sub_cancel_right]

#print axioms symm_one
#print axioms symm_step
end
end HigherReconstruction.DiagonalWord
