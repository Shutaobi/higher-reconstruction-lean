import HigherReconstruction.DiagonalBRTVFibreCoextendNativeFiniteGoodShiftPackage31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftTermInjective31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftPositiveExact31

/-! The still separately audited row witnesses are instantiated with
exactness and injectivity of the same finite ambient cap. Explicitly
keep the original R, original good shift and original augmentation.
This proves a native finite injective cochain only. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} [Fintype I]

theorem actualFibreFiniteGoodShiftResolution_le31 (s : Fibre k R F) (a : Affine F)
    (d : ℕ) (hcard : Fintype.card I ≤ d+1) :
    NativeAugmentedBoundedInjectiveCochain31 (actualFibreFiniteGoodShiftCochain31 s a)
      (actualFibreFiniteGoodShiftAug31 s a) d :=
  actualFibreFiniteGoodShiftPackage_of_rows31 s a d hcard
    (actualFibreQuotientHomGoodShiftCochain_termInjective31 s a
      (actualAmbientFiniteSelfInjectiveCochain31 a)
      (actualAmbientFiniteSelfInjectiveAug31 a) (actualAmbientFiniteSelfInjectiveAug_mono31 a)
      (actualAmbientFiniteSelfInjectiveAug_exact31 a) (actualAmbientFiniteSelfInjectiveCochain_term31 a))
    (actualFibreQuotientHomGoodShiftCochain_succExact31 s a (actualAmbientFiniteSelfInjectiveCochain31 a)
      (actualAmbientFiniteSelfInjectiveCochain_succExact31 a) (actualAmbientFiniteSelfInjectiveCochain_term31 a))

theorem actualFibreFiniteGoodShiftResolution31 (s : Fibre k R F) (a : Affine F) :
    NativeAugmentedBoundedInjectiveCochain31 (actualFibreFiniteGoodShiftCochain31 s a)
      (actualFibreFiniteGoodShiftAug31 s a) (Fintype.card I - 1) :=
  actualFibreFiniteGoodShiftResolution_le31 s a (Fintype.card I - 1)
    (by omega)

#print axioms actualFibreFiniteGoodShiftResolution_le31
#print axioms actualFibreFiniteGoodShiftResolution31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
