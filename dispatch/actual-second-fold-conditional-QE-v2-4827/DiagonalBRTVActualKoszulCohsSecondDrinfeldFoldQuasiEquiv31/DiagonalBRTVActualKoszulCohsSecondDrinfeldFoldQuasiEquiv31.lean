import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDrinfeldLiftShifts31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroEquivAllGrades31

/-! Upgrade the actual sized second strict Fold to a genuinely
graded quasi-equivalence from the equivalence of its *same* native
ordinary Fold. The two named localization clauses and the native
ordinary equivalence are explicit, and the original literal dg
matrix factorization target is unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open TableHomLift31 (liftTable strictConeFunctorHZero31 isEquivalence_of_liftTableHZeroDown31)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (h₂ : (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
  (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁))

include h₁ h₂ in
theorem actualKoszulCohsSecondDrinfeldFoldHZeroEquiv_of_native31
    (hFold : (nativeKoszulActualFoldAfterPerf31 s a).IsEquivalence) :
    (strictConeFunctorHZero31 (actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a)).IsEquivalence := by
  letI : (nativeKoszulActualFoldAfterPerf31 s a).IsEquivalence := hFold
  have hDown : (actualKoszulCohsSecondDrinfeldFoldDownHZero31 s Q₁ Q₂ a).IsEquivalence :=
    Functor.isEquivalence_of_iso (actualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31 s Q₁ Q₂ a h₁ h₂).symm
  exact isEquivalence_of_liftTableHZeroDown31 (Z2.literal (algebraMap k (P k I)) F).dg
    (actualKoszulCohsSecondDrinfeldFoldHZero31 s Q₁ Q₂ a) hDown

include h₁ h₂ in
def actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_native31
    (hFold : (nativeKoszulActualFoldAfterPerf31 s a).IsEquivalence) :
    HigherReconstruction.PointRecovery.Morita.QuasiEquivalence ⟨actualKoszulFiniteProjectiveObj31 F,Q₂.dg⟩
      ⟨_,liftTable (Z2.literal (algebraMap k (P k I)) F).dg⟩ :=
  (actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a).quasiEquivalence_of_HZeroEquiv31
    (actualKoszulCohsSecondDrinfeldLiftShifts31 Q₁ Q₂)
    (actualKoszulCohsSecondDrinfeldFoldHZeroEquiv_of_native31 s Q₁ Q₂ a h₁ h₂ hFold)

#print axioms actualKoszulCohsSecondDrinfeldFoldHZeroEquiv_of_native31
#print axioms actualKoszulCohsSecondDrinfeldFoldQuasiEquiv_of_native31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
