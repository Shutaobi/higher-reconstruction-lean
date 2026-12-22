import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicImageTarget31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicPullbackProperty31

/-! Same original first denominator theorem, using the already named
literal pullback family from the true Hom lift and the exact image
of the native strict quasi class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian PointRecovery.Morita
open TableHomLift31 (StrictClosedZeroConeImageTarget31)
universe u
variable {k I : Type u} [Field k]

theorem actualKoszulCohsFirstRepresentedAcyclic_pullback31 (F : P k I) :
    actualKoszulCohsFirstAcyclicPullbackProperty31 F = actualKoszulCohsHZeroQuasi31 F :=
  StrictClosedZeroConeImageTarget31.representedPullback_eq31
    (actualKoszulCohsFirstAcyclicImageTarget31 F)

#print axioms actualKoszulCohsFirstRepresentedAcyclic_pullback31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
