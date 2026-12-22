import HigherReconstruction.DiagonalBRTVNativeKoszulRestrictedResolvedConeDerivedIso31
import HigherReconstruction.DiagonalBRTVNativeKoszulOnKMapIsIsoOfProjectiveLiftVia31
import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowFoldIsIso31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroThroughStrictFac31

/-! A zero identity on the literal Fold of the actual restricted R
cone implies inversion of the very same raw arrow. The two precise
cone comparisons and the strict Fold facade bind all objects and maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev restrictedRconeFoldTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => restrictedRconeFoldTable31 F

private theorem nativeFoldStrict_labelRead31 (A : actualKoszulFiniteProjectiveObj31 F) :
    ((actualKoszulCohsStrictFold31 F).obj A).val = actualCohsFoldLabel31 A :=
  rfl

theorem nativeFold_resolvedCone_identZero_of_restrictedCone31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    {A B : BoundedCoh R} (f : A ⟶ B) (r : NativeKoszulProjectiveArrowLift31 (nativeKoszulHom31 s f))
    (h : (ℒ).ident (G.obj ((q31 F).obj (nativeKoszulObj31 s (chainCone31 f)))).val = 0) :
    (ℒ).ident (actualCohsFoldLabel31 (nativeKoszulProjectiveArrowCone31 r)) = 0 := by
  let C := nativeKoszulProjectiveArrowCone31 r
  let U := actualKoszulCohsStrictInclusion31 F ⋙ q31 F
  let S := actualKoszulCohsStrictFold31 F
  let Y := (q31 F).obj (nativeKoszulObj31 s (chainCone31 f))
  let e : U.obj C ≅ Y := nativeKoszulRestrictedResolvedConeDerivedIso31 s f r
  have hStrict : (ℒ).ident (S.obj C).val = 0 :=
    Table.originalHZero_literal_identZero_of_mappedIsoAndNatIso31 (ℒ) U G S η C Y e h
  exact (congrArg (fun Q : Z2.Label F => (ℒ).ident Q = 0) (nativeFoldStrict_labelRead31 C)).mp hStrict

theorem nativeFold_invertsRestrictedArrow_of_restrictedConeIdentZero31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    (a : Affine F) {A B : BoundedCoh R} (f : A ⟶ B)
    (h : (ℒ).ident (G.obj ((q31 F).obj (nativeKoszulObj31 s (chainCone31 f)))).val = 0) :
    IsIso (G.map ((q31 F).map (nativeKoszulHom31 s f))) := by
  obtain ⟨r⟩ := nativeKoszulProjectiveArrowLift_actual31 a (nativeKoszulHom31 s f)
  have hC := nativeFold_resolvedCone_identZero_of_restrictedCone31 s G η f r h
  exact nativeKoszul_onKMapIsIso_of_projectiveLiftVia31 G (actualKoszulCohsStrictFold31 F) η r
    (nativeKoszulProjectiveArrowLift_literalFoldIsIso31 r hC)

#print axioms nativeFold_resolvedCone_identZero_of_restrictedCone31
#print axioms nativeFold_invertsRestrictedArrow_of_restrictedConeIdentZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
