import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedEquiv31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveComparisonEquiv31

/-! The independently proved projective Cohs H⁰ localization is the exact native K-derived category, preserving the same strict projection. No dg equivalence is claimed by this ordinary comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsHZeroToNative31 (F : P k I) :
    Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ derived31 F :=
  actualKoszulCohsHZeroToQProj31 F ⋙ actualKoszulCohsProjectiveComparison31 F

def actualKoszulCohsHZeroDerivedNativeEquiv31 (a : Affine F) :
    ActualKoszulCohsHZeroDerived31 F ≌ derived31 F :=
  (actualKoszulCohsHZeroDerivedEquiv31 F).symm.trans (actualKoszulCohsProjectiveComparisonEquiv31 a)

def actualKoszulCohsHZeroDerivedNativeFac31 (a : Affine F) :
    actualKoszulCohsHZeroQ31 F ⋙ (actualKoszulCohsHZeroDerivedNativeEquiv31 a).functor ≅
      actualKoszulCohsHZeroToNative31 F := by
  let Q := actualKoszulCohsHZeroQ31 F
  let Y := actualKoszulCohsHZeroDerivedToQProj31 F
  let D := actualKoszulCohsProjectiveComparison31 F
  change Q ⋙ (Y ⋙ D) ≅ actualKoszulCohsHZeroToQProj31 F ⋙ D
  exact (Functor.associator Q Y D).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (actualKoszulCohsHZeroDerivedToQProj_fac31 F)) D

def actualKoszulCohsHZeroToNativeStrictFac31 (F : P k I) :
    actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsHZeroToNative31 F ≅
      actualKoszulCohsStrictInclusion31 F ⋙ q31 F :=
  (Functor.associator (actualKoszulCohsStrictToHZero31 F) (actualKoszulCohsHZeroToQProj31 F)
    (actualKoszulCohsProjectiveComparison31 F)).symm ≪≫
  Functor.isoWhiskerRight (actualKoszulCohsHZeroToQProj_fac31 F) (actualKoszulCohsProjectiveComparison31 F) ≪≫
  eqToIso (actualKoszulCohsProjectiveComparison_fac31 F)

#print axioms actualKoszulCohsHZeroToNative31
#print axioms actualKoszulCohsHZeroDerivedNativeEquiv31
#print axioms actualKoszulCohsHZeroDerivedNativeFac31
#print axioms actualKoszulCohsHZeroToNativeStrictFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
