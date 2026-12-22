import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicStrictPointwise31

/-! Extensional equality of the exact double inverse image and the
acyclic strict cone property, after the two typed arrow faces. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31 liftTableHZeroUp31)
universe u
variable {k I : Type u} [Field k]

theorem actualKoszulCohsFirstRepresentedAcyclic_strictPreimage31 (F : P k I) :
    (actualKoszulCohsFirstAcyclicPullbackProperty31 F).inverseImage
      (actualKoszulCohsStrictToHZero31 F) = actualKoszulCohsChosenAcyclicConeProperty31 F :=
  MorphismProperty.ext
    ((actualKoszulCohsFirstAcyclicPullbackProperty31 F).inverseImage
      (actualKoszulCohsStrictToHZero31 F))
    (actualKoszulCohsChosenAcyclicConeProperty31 F)
    (fun {A B} g => actualKoszulCohsFirstRepresentedAcyclic_strictPointwise31 (A:=A) (B:=B) g)

#print axioms actualKoszulCohsFirstRepresentedAcyclic_strictPreimage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
