import HigherReconstruction.DiagonalBRTVNativeFrameRestrictedFoldZeroOfStrictFac31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroRetractMap31

/-! The derived perfect object property is proved from the actual
bounded free lift, retract, and native qAc image, while its target
functor is held fixed rather than normalized during elaboration. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativeFoldPerfTransportTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativeFoldPerfTransportTable31 F

theorem nativeFoldBounded_projective_identZero_of_strictFac31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    [IsDomain (P k I)] (hF : F ≠ 0) {X : BoundedCoh R} (hX : NativeBoundedProjective31 X) :
    (ℒ).ident (G.obj ((q31 F).obj (nativeKoszulObj31 s X))).val = 0 := by
  let Y := nativeBoundedFreeFrames31 X hX
  let H := (nativeKoszulFunctor31 s ⋙ q31 F) ⋙ G
  have hY : (ℒ).ident (H.obj (nativeBoundedFreeFrameComplex31 Y)).val = 0 :=
    nativeFrameRestrictedFold_identZero_of_strictFac31 s G η hF Y
  exact Table.originalHZero_literal_identZero_retractMap31 (ℒ) H (nativeBoundedFreeFrameIn31 Y)
    (nativeBoundedFreeFrameOut31 Y) (nativeBoundedFreeFrameRetract31 Y) hY

theorem nativeFoldDerived_perfect_identZero_of_strictFac31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    [IsDomain (P k I)] (hF : F ≠ 0) {X : FirstDerived R} (hX : FirstDerivedPerfect31 X) :
    (ℒ).ident ((nativeKoszulDerived31 s ⋙ G).obj X).val = 0 := by
  obtain ⟨B,hB,⟨e⟩⟩ := hX
  let H := nativeKoszulDerived31 s ⋙ G
  have hb : (ℒ).ident (H.obj ((qAc R).obj B)).val = 0 :=
    nativeFoldBounded_projective_identZero_of_strictFac31 s G η hF hB
  exact Table.originalHZero_literal_identZero_of_mapIso31 (ℒ) H e hb

#print axioms nativeFoldBounded_projective_identZero_of_strictFac31
#print axioms nativeFoldDerived_perfect_identZero_of_strictFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
