import HigherReconstruction.DiagonalBRTVNativeDerivedConeVerdier31
import HigherReconstruction.DiagonalBRTVCWOmegaActualCor93Transport31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeFirst31

/-! Apply the published finite singular-Yoneda comparison even if
the standard singularity category is presented by a different concrete
localization constructor. W is the literal native derived cone criterion;
there is no arbitrary W or arbitrary first-derived comparison. The
external named data must give the same normalized Θ on ordinary maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient PointRecovery.Morita
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
open TableHomLift31 (liftTable)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {S : Type v} [Category.{w} S]
local notation "CW" => actualCW73FirstDerivedHomInvariant31 (R:=R) k
local notation "W" => nativeDerivedPerfectConeDenom31 R

theorem nativeTheta_isEquivalence_of_actualStandardCW93_31
    (P : FirstDerived R ⥤ S) [P.IsLocalization W]
    (C : S ≌ ActualSYHZeroObj31 k R)
    (hΘ : (qAc R ⋙ P) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    (nativeThetaHZeroAfterPerf31 k CW).IsEquivalence := by
  letI : (W).RespectsIso := by
    rw [nativeDerivedPerfectConeDenom_agrees31]
    exact MorphismProperty.map_respectsIso (perfectCone31 R) (qAc R)
  have hCone : ∀ {A B : BoundedCoh R} (f : A ⟶ B),
      (W) ((qAc R).map f) ↔ nativePerfectK31 R (chainCone31 f) := by
    intro A B f
    exact nativeDerivedPerfectConeDenom_on_native31 f
  exact actualThetaAfterPerf_isEquivalence_of_CW93_31 k CW W P @hCone C hΘ

def nativeWordActualSYArrow_of_actualStandardCW93_31
    (P : FirstDerived R ⥤ S) [P.IsLocalization W]
    (C : S ≌ ActualSYHZeroObj31 k R)
    (hΘ : (qAc R ⋙ P) ⋙ C.functor ≅ nativeThetaHZeroFunctor31 k) :
    (nativeWordTable31 k (nativePerfectK31 R)).Arrow (liftTable (actualSYTable31 k (R:=R))) := by
  letI : (nativeThetaHZeroAfterPerf31 k CW).IsEquivalence :=
    nativeTheta_isEquivalence_of_actualStandardCW93_31 k P C hΘ
  exact actualSYWordNativeFirstLiftArrow31 k ⟨inferInstance,inferInstance⟩

#print axioms nativeTheta_isEquivalence_of_actualStandardCW93_31
#print axioms nativeWordActualSYArrow_of_actualStandardCW93_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
