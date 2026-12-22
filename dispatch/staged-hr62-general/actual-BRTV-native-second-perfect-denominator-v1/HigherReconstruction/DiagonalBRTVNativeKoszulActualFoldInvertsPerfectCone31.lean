import HigherReconstruction.DiagonalBRTVNativeKoszulRestrictedConeIso31
import HigherReconstruction.DiagonalBRTVNativeKoszulOnKFoldIsIsoOfProjectiveLift31
import HigherReconstruction.DiagonalBRTVNativeRActualFoldPerfectObjects31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31

/-! Same native second denominator: transport perfectness of the actual
R cone to the same resolved projective K cone, then use the actual
Fold contraction test. No external bridge or unrelated arrow is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev rawPerfectConeFoldLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => rawPerfectConeFoldLiteralTable31 F

theorem nativeKoszulActualFold_inverts_nativePerfectCone31 (a : Affine F)
    {A B : BoundedCoh R} (f : A ⟶ B) (hf : (perfectCone31 R) f) :
    IsIso ((actualKoszulCohsDerivedFoldOnK31 a).map ((q31 F).map (nativeKoszulHom31 s f))) := by
  let g := nativeKoszulHom31 s f
  obtain ⟨r⟩ := nativeKoszulProjectiveArrowLift_actual31 a g
  let C := nativeKoszulProjectiveArrowCone31 r
  let H := actualKoszulCohsDerivedFoldOnK31 a
  let e : (q31 F).obj C.val ≅ (q31 F).obj (nativeKoszulObj31 s (chainCone31 f)) :=
    nativeKoszulProjectiveArrowConeDerivedIso31 r ≪≫ (q31 F).mapIso (nativeKoszulRestrictedConeIso31 s f)
  have h0 : (ℒ).ident (H.obj ((q31 F).obj (nativeKoszulObj31 s (chainCone31 f)))).val = 0 :=
    nativeRActualDerivedFold_perfect_identZero31 s a (X:= (qAc R).obj (chainCone31 f))
      (show FirstDerivedPerfect31 ((qAc R).obj (chainCone31 f)) from hf)
  let j : H.obj ((q31 F).obj C.val) ≅ (⟨actualCohsFoldLabel31 C⟩ : Table.OriginalHZeroObj31 (ℒ)) :=
    (actualKoszulCohsDerivedFoldOnK_strict31 a).app C
  have hC : (ℒ).ident (actualCohsFoldLabel31 C) = 0 :=
    Table.originalHZero_literal_identZero_iso31 (ℒ) ((H.mapIso e).symm ≪≫ j) h0
  exact nativeKoszul_onKFoldMapIsIso_of_projectiveLift31 a r hC

theorem nativeKoszulActualFold_inverts_nativePerfectGenerators31 (a : Affine F) :
    (perfectCone31 R).IsInvertedBy
      ((qAc R ⋙ nativeKoszulDerived31 s) ⋙ actualKoszulCohsDerivedFoldOnK31 a) := by
  intro A B f hf
  let H := actualKoszulCohsDerivedFoldOnK31 a
  change IsIso (H.map ((nativeKoszulDerived31 s).map ((qAc R).map f)))
  rw [nativeKoszulDerived_map31]
  exact nativeKoszulActualFold_inverts_nativePerfectCone31 s a f hf

theorem nativeKoszulActualFold_inverts_nativePerfectFamily31 (a : Affine F) :
    (nativeKoszulPerfectConeFamily31 s).IsInvertedBy (actualKoszulCohsDerivedFoldOnK31 a) :=
  (MorphismProperty.IsInvertedBy.map_iff (perfectCone31 R) (qAc R ⋙ nativeKoszulDerived31 s)
    (actualKoszulCohsDerivedFoldOnK31 a)).2 (nativeKoszulActualFold_inverts_nativePerfectGenerators31 s a)

#print axioms nativeKoszulActualFold_inverts_nativePerfectCone31
#print axioms nativeKoszulActualFold_inverts_nativePerfectGenerators31
#print axioms nativeKoszulActualFold_inverts_nativePerfectFamily31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
