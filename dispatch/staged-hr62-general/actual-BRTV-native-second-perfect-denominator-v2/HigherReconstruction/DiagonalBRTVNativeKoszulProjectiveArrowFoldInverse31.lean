import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowCone31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldLiteralToTotalContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldContractibleConeInvertible31

/-! The same resolved arrow's exact literal H⁰ inverse, separated
from the ordinary Fold functor's dependent category projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev foldSecondConeRawLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => foldSecondConeRawLiteralTable31 F

theorem nativeKoszulProjectiveArrowLift_literalFoldInvertible31
    {A B : KoszulBounded31 F} {f : A ⟶ B} (r : NativeKoszulProjectiveArrowLift31 f)
    (h : (ℒ).ident (actualCohsFoldLabel31 (nativeKoszulProjectiveArrowCone31 r)) = 0) :
    (ℒ).Invertible (Table.degreeZero (actualCohsFoldLiteralStrictCycle31
      (A:=r.left) (B:=r.right) r.arrow)) := by
  obtain ⟨G,hG⟩ := actualCohsFoldLiteral_totalContractionOfIdentZero31
    (nativeKoszulProjectiveArrowCone31 r) h
  exact actualCohsFoldLiteral_contractibleConeInvertible31 (A:=r.left) (B:=r.right) r.arrow G hG

#print axioms nativeKoszulProjectiveArrowLift_literalFoldInvertible31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
