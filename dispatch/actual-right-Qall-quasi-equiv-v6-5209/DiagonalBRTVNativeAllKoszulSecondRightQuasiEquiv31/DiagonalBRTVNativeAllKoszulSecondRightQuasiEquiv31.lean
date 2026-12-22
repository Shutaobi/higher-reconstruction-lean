import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondRightOrdinaryComparison31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDrinfeldLiftShifts31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroEquivAllGrades31

/-! The actual strict Q₂→Q_all map is a genuine all-grade
quasi-equivalence under the specified quotient applicability, using
the original shifts and the exact ordinary right comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
set_option maxRecDepth 4700

include a h₁ h₂ in
theorem nativeAllKoszulSecondRightHZero_isEquiv31 (h : NativeAllKoszulPublishedVerdier31 s Q) :
    (nativeAllKoszulSecondRightHZero31 s Q Q₁ Q₂).IsEquivalence := by
  let L := nativeAllKoszulSecondRightHZero31 s Q Q₁ Q₂
  let E := (nativeAllKoszulOrdinaryExactEquiv31 s Q h).functor
  letI : (L ⋙ E).IsEquivalence := Functor.isEquivalence_of_iso
    (nativeAllKoszulSecondRightOrdinaryIso31 s Q Q₁ Q₂ a h₁ h₂ h).symm
  exact Functor.isEquivalence_of_comp_right L E

def nativeAllKoszulSecondRightQuasiEquiv31 (h : NativeAllKoszulPublishedVerdier31 s Q) :
    QuasiEquivalence
      (PointRecovery.Morita.Category.mk (actualKoszulFiniteProjectiveObj31 F) Q₂.dg)
      (PointRecovery.Morita.Category.mk (KoszulBounded31 F) Q.dg) :=
  (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).quasiEquivalence_of_HZeroEquiv31
    (actualKoszulCohsSecondDrinfeldLiftShifts31 Q₁ Q₂)
    (nativeAllKoszulSecondRightHZero_isEquiv31 s Q Q₁ Q₂ a h₁ h₂ h)

#print axioms nativeAllKoszulSecondRightHZero_isEquiv31
#print axioms nativeAllKoszulSecondRightQuasiEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
