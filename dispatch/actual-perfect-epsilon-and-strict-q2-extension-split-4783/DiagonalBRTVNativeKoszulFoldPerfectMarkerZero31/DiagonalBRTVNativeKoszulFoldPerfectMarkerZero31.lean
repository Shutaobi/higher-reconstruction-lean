import HigherReconstruction.DiagonalBRTVNativeFoldProjectiveLiftConeZero31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroObjectCover31
import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! An exact perfect marker in the actual native derived K category.
Use the checked object-cover transport without desugaring the
localizations inside the chosen first-quotient Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

def nativeKoszulPerfectProjectiveLabel31 (A : actualKoszulFiniteProjectiveObj31 F) : Prop :=
  ∃ X : FirstDerived R, FirstDerivedPerfect31 X ∧
    Nonempty ((nativeKoszulDerived31 s).obj X ≅ (q31 F).obj A.val)

variable [Fintype I]

private abbrev nativePerfectMarkerLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativePerfectMarkerLiteralTable31 F

theorem nativeKoszulFoldPerfect_identZeroOfStrictFac31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    (hG : ∀ X : FirstDerived R, FirstDerivedPerfect31 X →
      (ℒ).ident ((nativeKoszulDerived31 s ⋙ G).obj X).val = 0)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    (ℒ).ident (actualCohsFoldLabel31 A) = 0 := by
  let R₁ := nativeKoszulDerived31 s
  let Y := (q31 F).obj A.val
  have hY : (ℒ).ident (G.obj Y).val = 0 :=
    Table.originalHZero_literal_identZero_of_mappedObjectCover31 (ℒ) R₁ G FirstDerivedPerfect31 hG Y h
  exact nativeFoldStrictLabel_identZero_of_imageIso31 G η A Y (Iso.refl Y) hY

#print axioms nativeKoszulPerfectProjectiveLabel31
#print axioms nativeKoszulFoldPerfect_identZeroOfStrictFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
