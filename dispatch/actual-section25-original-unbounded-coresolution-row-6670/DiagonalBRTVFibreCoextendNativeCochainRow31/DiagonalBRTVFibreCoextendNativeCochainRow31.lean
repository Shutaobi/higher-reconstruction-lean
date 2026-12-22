import HigherReconstruction.DiagonalBRTVFibreCoextendNativeCochain31
import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneShortExact31
import HigherReconstruction.DiagonalBRTVFibreCoextendInjective31

/-! Termwise exactness of the same two actual ambient cochain maps on a
supplied injective ambient cochain. This is not an existence theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreQuotientHomCochain_termInjective31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (n : ℤ) (h : CategoryTheory.Injective (actualAmbientModuleCatAt31 J n)) :
    CategoryTheory.Injective (ModuleCat.of R ((actualFibreQuotientHomCochain31 s J).X n)) :=
  actualFibreCoextendScalars_injective31 s (actualAmbientModuleCatAt31 J n) h

theorem actualFibreQuotientHomCochain_shortExactData31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S) (n : ℤ)
    (h : CategoryTheory.Injective (actualAmbientModuleCatAt31 J n)) :
    Function.Injective ((actualFibreQuotientHomEvalOneChain31 s J).app n) ∧
      Function.Exact ((actualFibreQuotientHomEvalOneChain31 s J).app n)
        ((actualAmbientEquationCochainMap31 F J).app n) ∧
      Function.Surjective ((actualAmbientEquationCochainMap31 F J).app n) :=
  actualFibreCoextendEvalOne_shortExactData31 s a (actualAmbientModuleCatAt31 J n) h

#print axioms actualFibreQuotientHomCochain_termInjective31
#print axioms actualFibreQuotientHomCochain_shortExactData31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
