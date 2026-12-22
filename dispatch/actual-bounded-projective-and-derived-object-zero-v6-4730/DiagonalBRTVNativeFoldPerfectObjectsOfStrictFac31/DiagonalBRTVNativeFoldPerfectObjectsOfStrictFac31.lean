import HigherReconstruction.DiagonalBRTVNativeFoldBoundedProjectiveOfStrictFac31

/-! Transport zero to the actual derived object through its exact
projective representative. Read qAc's object equality once, instead of
forcing the chosen native restriction construction to reduce at use. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativeFoldPerfDerivedTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativeFoldPerfDerivedTable31 F

theorem nativeFoldDerived_projectedObj31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ)) (B : BoundedCoh R) :
    (nativeKoszulDerived31 s ⋙ G).obj ((qAc R).obj B) =
      G.obj ((q31 F).obj (nativeKoszulObj31 s B)) := rfl

theorem nativeFoldDerived_perfect_identZero_of_strictFac31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    [IsDomain (P k I)] (hF : F ≠ 0) {X : FirstDerived R} (hX : FirstDerivedPerfect31 X) :
    (ℒ).ident ((nativeKoszulDerived31 s ⋙ G).obj X).val = 0 := by
  obtain ⟨B,hB,⟨e⟩⟩ := hX
  let H := nativeKoszulDerived31 s ⋙ G
  have hB₀ :
      (ℒ).ident (G.obj ((q31 F).obj (nativeKoszulObj31 s B))).val = 0 :=
    nativeFoldBounded_projective_identZero_of_strictFac31 s G η hF (X:=B) hB
  have hEq := congrArg (fun W : Table.OriginalHZeroObj31 (ℒ) => (ℒ).ident W.val = 0)
    (nativeFoldDerived_projectedObj31 s G B)
  have hB₁ : (ℒ).ident (H.obj ((qAc R).obj B)).val = 0 := hEq.mpr hB₀
  exact Table.originalHZero_literal_identZero_of_mapIso31 (ℒ) H (X:=(qAc R).obj B) (Y:=X) e hB₁

#print axioms nativeFoldDerived_projectedObj31
#print axioms nativeFoldDerived_perfect_identZero_of_strictFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
