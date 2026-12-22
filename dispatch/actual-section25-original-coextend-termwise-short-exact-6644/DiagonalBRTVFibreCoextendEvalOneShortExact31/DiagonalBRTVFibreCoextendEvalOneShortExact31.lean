import HigherReconstruction.DiagonalBRTVAmbientEquationInjectiveDivisible31
import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneKernel31
import Mathlib.Algebra.Exact

/-! The literal coextension evaluation and the original equation
multiplication form a short exact row on each supplied injective term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendEvalOne_shortExactData31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : ModuleCat.{u} S) (hJ : CategoryTheory.Injective J) :
    Function.Injective (actualFibreCoextendEvalOne31 s J) ∧
      Function.Exact (actualFibreCoextendEvalOne31 s J) (LinearMap.lsmul S J F) ∧
      Function.Surjective (LinearMap.lsmul S J F) := by
  refine ⟨actualFibreCoextendEvalOne_injective31 s J, ?_,
    actualAmbientEquation_smul_surjective_on_injective31 a J hJ⟩
  exact LinearMap.exact_iff.mpr (actualFibreCoextendEvalOne_range31 s J).symm

#print axioms actualFibreCoextendEvalOne_shortExactData31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
