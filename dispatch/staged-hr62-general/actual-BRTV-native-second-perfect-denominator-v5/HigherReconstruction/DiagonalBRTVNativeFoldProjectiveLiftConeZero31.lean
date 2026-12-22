import HigherReconstruction.DiagonalBRTVNativeKoszulOnKMapIsIsoOfProjectiveLiftVia31
import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowFoldIsIso31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroThroughStrictFac31

/-! The resolved cone detects inversion on the same actual strict K
arrow. The target zero may be on any genuinely isomorphic K-derived
object, with the exact isomorphism supplied before specializing R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev projectiveConeFoldLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => projectiveConeFoldLiteralTable31 F

private theorem projectiveConeFold_identZero_transportLabel31 {l : Type*} {k' : Type*} [Field k']
    (T : Table k' l) (X Y : l) (e : X = Y) (h : T.ident X = 0) : T.ident Y = 0 := by
  subst Y
  exact h

private theorem projectiveConeFoldStrict_labelRead31 (A : actualKoszulFiniteProjectiveObj31 F) :
    ((actualKoszulCohsStrictFold31 F).obj A).val = actualCohsFoldLabel31 A := rfl

theorem nativeFoldStrictLabel_identZero_of_imageIso31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    (C : actualKoszulFiniteProjectiveObj31 F) (Y : KoszulBounded31.derived31 F)
    (e : (q31 F).obj C.val ≅ Y) (h : (ℒ).ident (G.obj Y).val = 0) :
    (ℒ).ident (actualCohsFoldLabel31 C) = 0 := by
  let U := actualKoszulCohsStrictInclusion31 F ⋙ q31 F
  let S := actualKoszulCohsStrictFold31 F
  have hs : (ℒ).ident (S.obj C).val = 0 :=
    Table.originalHZero_literal_identZero_of_mappedIsoAndNatIso31 (ℒ) U G S η C Y e h
  have he : (S.obj C).val = actualCohsFoldLabel31 C := projectiveConeFoldStrict_labelRead31 C
  exact projectiveConeFold_identZero_transportLabel31 (ℒ) (S.obj C).val (actualCohsFoldLabel31 C) he hs

theorem nativeFold_invertsArrow_of_projectiveConeImageIdentZero31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    {A B : KoszulBounded31 F} {f : A ⟶ B} (r : NativeKoszulProjectiveArrowLift31 f)
    (Y : KoszulBounded31.derived31 F)
    (e : (q31 F).obj (nativeKoszulProjectiveArrowCone31 r).val ≅ Y) (h : (ℒ).ident (G.obj Y).val = 0) :
    IsIso (G.map ((q31 F).map f)) := by
  have hC := nativeFoldStrictLabel_identZero_of_imageIso31 G η
    (nativeKoszulProjectiveArrowCone31 r) Y e h
  exact nativeKoszul_onKMapIsIso_of_projectiveLiftVia31 G (actualKoszulCohsStrictFold31 F) η r
    (nativeKoszulProjectiveArrowLift_literalFoldIsIso31 r hC)

#print axioms nativeFoldStrictLabel_identZero_of_imageIso31
#print axioms nativeFold_invertsArrow_of_projectiveConeImageIdentZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
