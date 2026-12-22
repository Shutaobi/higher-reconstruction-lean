import HigherReconstruction.DiagonalBRTVNativeKoszulOnKMapIsIsoOfProjectiveLiftVia31
import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowFoldIsIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKStrict31

/-! Apply the abstract, fixed-target square to the original Fold, the
known strict Fold natural isomorphism, and the same proved cone inverse. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev foldSecondLiftLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => foldSecondLiftLiteralTable31 F

theorem nativeKoszul_onKFoldMapIsIso_of_projectiveLift31 (a : Affine F)
    {A B : KoszulBounded31 F} {f : A ⟶ B} (r : NativeKoszulProjectiveArrowLift31 f)
    (h : (ℒ).ident (actualCohsFoldLabel31 (nativeKoszulProjectiveArrowCone31 r)) = 0) :
    IsIso ((actualKoszulCohsDerivedFoldOnK31 a).map ((q31 F).map f)) :=
  nativeKoszul_onKMapIsIso_of_projectiveLiftVia31
    (actualKoszulCohsDerivedFoldOnK31 a) (actualKoszulCohsStrictFold31 F)
    (actualKoszulCohsDerivedFoldOnK_strict31 a) r (nativeKoszulProjectiveArrowLift_literalFoldIsIso31 r h)

#print axioms nativeKoszul_onKFoldMapIsIso_of_projectiveLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
