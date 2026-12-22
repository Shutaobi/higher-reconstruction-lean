import D5ActualOnOpenFullSectionBaseChange
import D5ActualAtlasFiniteAffineIntersections
import HROriginalKMSixCompletedCartesian
import Mathlib.RingTheory.Localization.Away.Basic

/-! Apply the cartesian-section construction to the actual adic
contraction. The principal map is the literal localization of the
exact ring morphism; the old full-section proof is kept explicit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMSixCompletedCartesian
open HROriginalKMSixArcGlued HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
universe u
variable {A B : Type u} [CommRing A] [CommRing B]

def nativeActualAwayMap (f : A →+* B) (a : A) :
    Localization.Away a →+* Localization.Away (f a) :=
  IsLocalization.Away.lift a (g := (algebraMap B (Localization.Away (f a))).comp f)
    (IsLocalization.Away.algebraMap_isUnit (f a))

theorem nativeActualAwayMap_comp (f : A →+* B) (a : A) :
    (nativeActualAwayMap f a).comp (algebraMap A (Localization.Away a)) =
      (algebraMap B (Localization.Away (f a))).comp f :=
  IsLocalization.Away.lift_comp _ _

theorem nativeActualSpecAwayMap_square (f : A →+* B) (a : A) :
    exactSpecMap (nativeActualAwayMap f a) ≫ nativeSpecPrincipalImmersion (CommRingCat.of A) a =
      nativeSpecPrincipalImmersion (CommRingCat.of B) (f a) ≫ exactSpecMap f := by
  simp only [nativeSpecPrincipalImmersion, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    nativeActualAwayMap_comp]

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5Completed_fullSection_on_actual_principal
    (a : Surface c)
    (s₀ : Spec (CommRingCat.of (Localization.Away a)) ⟶ originalSixArcGlued K c)
    (old : IsPullback s₀ (𝟙 _) (originalSixArcContraction K c i hi)
      (nativeSpecPrincipalImmersion (CommRingCat.of (Surface c)) a)) :
    ∃ s₂ : Spec (CommRingCat.of (Localization.Away (morphism c a))) ⟶ originalSixCompletedGlued K c i hi,
      s₂ ≫ originalSixCompletedToArc K c i hi = exactSpecMap (nativeActualAwayMap (morphism c) a) ≫ s₀ ∧
      IsPullback s₂ (𝟙 _) (originalSixCompletedContraction K c i hi)
        (nativeSpecPrincipalImmersion (CommRingCat.of (Local.BaseRing c)) (morphism c a)) :=
  nativeActualPullback_fullSection_afterBaseChange (originalSixCompleted_global_cartesian K c i hi) s₀ old
    (nativeActualSpecAwayMap_square (morphism c) a)

#print axioms nativeActualAwayMap_comp
#print axioms nativeActualSpecAwayMap_square
#print axioms nativeD5Completed_fullSection_on_actual_principal
end HigherReconstruction.D5ActualAffine
end
