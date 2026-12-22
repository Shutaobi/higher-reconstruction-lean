import HigherReconstruction.DiagonalBRTVActualCommonQuartetNativeHZero31
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! The actual Q_all middle comparison reads the identical
selected native alpha class on both sides. This is an equality
on the original coker-to-residue arrow, not only on its objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31
open MvPowerSeries DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))
variable (hK : NativeAllKoszulPublishedVerdier31 s Q)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 4700

def actualCommonQuartetSelectedNativeSquare31 :=
  (actualCommonQuartetNativeHZeroIso31 s Q Q₁ Q₂ a h₁ h₂ hK).hom.naturality
    ((qAc R ⋙ qPerf31 R).map (SYStalk.SelectedFirstLocalization.selectedArrow s h hb))

#print axioms actualCommonQuartetSelectedNativeSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
