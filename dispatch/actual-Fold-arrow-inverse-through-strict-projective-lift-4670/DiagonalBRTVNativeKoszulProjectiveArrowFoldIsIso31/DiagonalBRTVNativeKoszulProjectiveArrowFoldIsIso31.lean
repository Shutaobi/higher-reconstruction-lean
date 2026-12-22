import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowCone31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldLiteralToTotalContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldContractibleConeInvertible31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldLiteralFac31

/-! A genuine zero identity of the resolved literal Fold cone inverts
the very same resolved strict Fold arrow. Both original homotopies
come from the actual native cone contraction and the checked 4495 test. -/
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
  obtain ⟨G,hG⟩ := actualCohsFoldLiteral_totalContractionOfIdentZero31 (nativeKoszulProjectiveArrowCone31 r) h
  have hInv := actualCohsFoldLiteral_contractibleConeInvertible31 (A:=r.left) (B:=r.right) r.arrow G hG
  let T := actualKoszulFiniteProjectiveCohsTable31 F
  let z : T.ZMap r.left r.right 0 := actualCohsFoldSourceStrictCycle31 (A:=r.left) (B:=r.right) r.arrow
  change IsIso ((actualCohsFoldLiteralHZeroFunctor31 F).map
    (show (⟨r.left⟩ : Table.OriginalHZeroObj31 T) ⟶ ⟨r.right⟩ from Table.degreeZero z))
  exact Table.closedHZeroReadbackFunctor_classIsIso31 _ _ (actualCohsFoldLiteralReadback31 F) z hInv

#print axioms nativeKoszulProjectiveArrowLift_literalFoldIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
