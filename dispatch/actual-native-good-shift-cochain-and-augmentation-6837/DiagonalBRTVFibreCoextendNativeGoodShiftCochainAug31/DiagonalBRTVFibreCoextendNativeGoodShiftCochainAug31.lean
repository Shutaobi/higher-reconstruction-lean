import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftCochain31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftAugment31

/-! The actual quotient R augmentation of the same GoodShift.
No support or higher-exactness assertion is used here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} [Fintype I]

def actualFibreQuotientHomGoodShiftCochainAug31 (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} (P k I)) (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    R →ₗ[R] (actualFibreQuotientHomGoodShiftCochain31 s J).X 0 :=
  actualFibreQuotientHomGoodShiftAug31 s a J ι hι h₀ h₁ hJ₀

theorem actualFibreQuotientHomGoodShiftCochainAug_injective31 (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} (P k I)) (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    Function.Injective (actualFibreQuotientHomGoodShiftCochainAug31 s a J ι hι h₀ h₁ hJ₀) :=
  actualFibreQuotientHomGoodShiftAug_injective31 s a J ι hι h₀ h₁ hJ₀

theorem actualFibreQuotientHomGoodShiftCochainAug_exact31 (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} (P k I)) (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    Function.Exact (actualFibreQuotientHomGoodShiftCochainAug31 s a J ι hι h₀ h₁ hJ₀)
      ((actualFibreQuotientHomGoodShiftCochain31 s J).d 0) := by
  rw [actualFibreQuotientHomGoodShiftCochain_d_zero31 s J]
  exact actualFibreQuotientHomGoodShiftAug_exact31 s a J ι hι h₀ h₁ hJ₀

theorem actualFibreQuotientHomGoodShiftCochainAug_read31 (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} (P k I)) (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) {r : R}
    (hr : actualFibreCoextendDegreeOneRead31 s J ι z.val r) :
    actualFibreQuotientHomGoodShiftCochainAug31 s a J ι hι h₀ h₁ hJ₀ r =
      (LinearMap.range ((actualFibreQuotientHomCochain31 s J).d 0)).mkQ z.val :=
  actualFibreQuotientHomGoodShiftAug_read31 s a J ι hι h₀ h₁ hJ₀ z hr

#print axioms actualFibreQuotientHomGoodShiftCochainAug31
#print axioms actualFibreQuotientHomGoodShiftCochainAug_injective31
#print axioms actualFibreQuotientHomGoodShiftCochainAug_exact31
#print axioms actualFibreQuotientHomGoodShiftCochainAug_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
