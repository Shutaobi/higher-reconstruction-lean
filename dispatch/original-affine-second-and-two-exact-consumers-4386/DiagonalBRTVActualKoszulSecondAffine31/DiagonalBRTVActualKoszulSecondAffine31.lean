import HigherReconstruction.DiagonalBRTVActualKoszulDerivedAffine31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondEquivalence31

/-! The same original second localization, now with its own genuine
Cartier comparison discharged over the original affine chart. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)

def nativeKoszulAfterPerfEquiv_affine31 :
    SecondDerived31 R ≌ nativeKoszulSecondDerived31 s :=
  nativeKoszulAfterPerf_equiv_of_first31 s (nativeKoszulDerived_isEquivalence_affine31 s a)

theorem nativeKoszulAfterPerfEquiv_affine_functor31 :
    (nativeKoszulAfterPerfEquiv_affine31 s a).functor = nativeKoszulAfterPerf31 s :=
  nativeKoszulAfterPerf_equiv_functor31 s (nativeKoszulDerived_isEquivalence_affine31 s a)

#print axioms nativeKoszulAfterPerfEquiv_affine31
#print axioms nativeKoszulAfterPerfEquiv_affine_functor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
