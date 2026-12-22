import HigherReconstruction.DiagonalBRTVNativeFoldRestrictedConeInvert31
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
  let G := actualKoszulCohsDerivedFoldOnK31 a
  let C := chainCone31 f
  have h₀ : (ℒ).ident ((nativeKoszulDerived31 s ⋙ G).obj ((qAc R).obj C)).val = 0 :=
    nativeRActualDerivedFold_perfect_identZero31 s a (X:=(qAc R).obj C)
      (show FirstDerivedPerfect31 ((qAc R).obj C) from hf)
  have hEq := congrArg (fun W : Table.OriginalHZeroObj31 (ℒ) => (ℒ).ident W.val = 0)
    (nativeFoldDerived_projectedObj31 s G C)
  exact nativeFold_invertsRestrictedArrow_of_restrictedConeIdentZero31 s G
    (actualKoszulCohsDerivedFoldOnK_strict31 a) a f (hEq.mp h₀)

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
