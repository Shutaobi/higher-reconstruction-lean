import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowFoldInverse31
import HigherReconstruction.DiagonalBRTVNativeKoszulStrictFoldClassInverts31

/-! Apply the exact strict Fold class adapter to the genuine inverse
of the resolved arrow. The native cone contraction remains separate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev foldSecondConeLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => foldSecondConeLiteralTable31 F

theorem nativeKoszulProjectiveArrowLift_literalFoldIsIso31
    {A B : KoszulBounded31 F} {f : A ⟶ B} (r : NativeKoszulProjectiveArrowLift31 f)
    (h : (ℒ).ident (actualCohsFoldLabel31 (nativeKoszulProjectiveArrowCone31 r)) = 0) :
    IsIso ((actualKoszulCohsStrictFold31 F).map (show r.left ⟶ r.right from r.arrow)) := by
  let g : r.left ⟶ r.right := r.arrow
  have hraw := nativeKoszulProjectiveArrowLift_literalFoldInvertible31 r h
  have he : actualKoszulCohsStrictFoldDataClass31 (A:=r.left) (B:=r.right) g =
      Table.degreeZero (actualCohsFoldLiteralStrictCycle31 (A:=r.left) (B:=r.right) r.arrow) :=
    actualKoszulCohsStrictFoldDataClass_read31 (A:=r.left) (B:=r.right) g
  have hz : nativeKoszulCohsFoldClassInvertible31 F g :=
    (congrArg (fun w : (ℒ).Hom (actualCohsFoldLabel31 r.left) (actualCohsFoldLabel31 r.right) 0 =>
      (ℒ).Invertible w) he).mpr hraw
  exact nativeKoszulCohsFoldClassInverts31 F g hz

#print axioms nativeKoszulProjectiveArrowLift_literalFoldIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
