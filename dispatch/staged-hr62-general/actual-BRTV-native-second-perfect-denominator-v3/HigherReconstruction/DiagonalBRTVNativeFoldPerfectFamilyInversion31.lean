import HigherReconstruction.DiagonalBRTVNativeFoldRestrictedConeInvert31
import HigherReconstruction.DiagonalBRTVNativeFoldPerfectObjectsOfStrictFac31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31

/-! The actual native perfect-cone family is inverted by a same-source
Fold with the checked strict facade and perfect-object vanishing.
All three transports are typed before choosing the concrete H₁. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev abstractPerfectFamilyFoldTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => abstractPerfectFamilyFoldTable31 F

def NativeFoldZeroOnOriginalPerfect31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ)) : Prop :=
  ∀ ⦃X : FirstDerived R⦄, FirstDerivedPerfect31 X → (ℒ).ident ((nativeKoszulDerived31 s ⋙ G).obj X).val = 0

omit [Fintype I] in
theorem nativeFold_identZeroOnRestrictedPerfectCone31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (hp : NativeFoldZeroOnOriginalPerfect31 s G) {A B : BoundedCoh R} (f : A ⟶ B) (hf : (perfectCone31 R) f) :
    (ℒ).ident (G.obj ((q31 F).obj (nativeKoszulObj31 s (chainCone31 f)))).val = 0 := by
  let C := chainCone31 f
  have e := nativeFoldDerived_projectedObj31 s G C
  have h : (ℒ).ident ((nativeKoszulDerived31 s ⋙ G).obj ((qAc R).obj C)).val = 0 :=
    hp (X:=(qAc R).obj C) (show FirstDerivedPerfect31 ((qAc R).obj C) from hf)
  have hEq := congrArg (fun W : Table.OriginalHZeroObj31 (ℒ) => (ℒ).ident W.val = 0) e
  exact hEq.mp h

theorem nativeFold_invertsPerfectGeneratorsOfStrictFac31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    (a : Affine F) (hp : NativeFoldZeroOnOriginalPerfect31 s G) :
    (perfectCone31 R).IsInvertedBy ((qAc R ⋙ nativeKoszulDerived31 s) ⋙ G) := by
  intro A B f hf
  change IsIso (G.map ((nativeKoszulDerived31 s).map ((qAc R).map f)))
  rw [nativeKoszulDerived_map31 s f]
  exact nativeFold_invertsRestrictedArrow_of_restrictedConeIdentZero31 s G η a f
    (nativeFold_identZeroOnRestrictedPerfectCone31 s G hp f hf)

theorem nativeFold_invertsPerfectFamilyOfStrictFac31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    (a : Affine F) (hp : NativeFoldZeroOnOriginalPerfect31 s G) :
    (nativeKoszulPerfectConeFamily31 s).IsInvertedBy G :=
  (MorphismProperty.IsInvertedBy.map_iff (perfectCone31 R) (qAc R ⋙ nativeKoszulDerived31 s) G).2
    (nativeFold_invertsPerfectGeneratorsOfStrictFac31 s G η a hp)

#print axioms nativeFold_identZeroOnRestrictedPerfectCone31
#print axioms nativeFold_invertsPerfectGeneratorsOfStrictFac31
#print axioms nativeFold_invertsPerfectFamilyOfStrictFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
