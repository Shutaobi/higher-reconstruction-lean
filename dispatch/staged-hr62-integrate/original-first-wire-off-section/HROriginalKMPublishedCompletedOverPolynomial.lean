import HROriginalKMPublishedIndependentCompleted
import HROriginalKMIndependentOldRawWireOverPolynomial
import D5ActualOriginalWireSurfacePolynomialMono

/-! The completed independently published graph, mapped through
its original polynomial ambient. The displayed completed square
stays Cartesian over the literal polynomial target because the
fixed original wire equation gives a mono. No scheme-theoretic
closure is re-formed after taking the arc or completing. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedOverPolynomial
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalRawAmbientGlobalPolynomial
open HROriginalKMOriginalRawGraphChartOverPolynomial HROriginalKMSixCompletedCartesian
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalWireArcEquation
universe u v

private theorem cartesian_still_over_larger {C : Type u} [Category.{v} C]
    {P X Y S T : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback a b f g) (j : S ⟶ T) [Mono j] :
    IsPullback a b (f ≫ j) (g ≫ j) := by
  have w : a ≫ (f ≫ j) = b ≫ (g ≫ j) := by rw [← Category.assoc, h.w, Category.assoc]
  let test (D : PullbackCone (f ≫ j) (g ≫ j)) : D.fst ≫ f = D.snd ≫ g :=
    (cancel_mono j).mp (by simpa only [Category.assoc] using D.condition)
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  exact PullbackCone.IsLimit.mk w (fun D => h.lift D.fst D.snd (test D))
    (fun D => h.lift_fst D.fst D.snd (test D))
    (fun D => h.lift_snd D.fst D.snd (test D))
    (fun D m hm₁ hm₂ => h.hom_ext (hm₁.trans (h.lift_fst D.fst D.snd (test D)).symm)
      (hm₂.trans (h.lift_snd D.fst D.snd (test D)).symm))

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def publishedCompletionToOriginalPolynomial :=
  originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi) ≫ originalWireSurfaceToPolynomial K

def publishedIndependentCompletedForgetToOld :=
  publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi

theorem publishedIndependentCompleted_over_originalPolynomial_isPullback :
    IsPullback (publishedIndependentCompletedForgetToOld K c i hi)
      (publishedIndependentCompletedContraction K c i hi)
      (independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K)
      (publishedCompletionToOriginalPolynomial K c i hi) := by
  letI : Mono (originalWireSurfaceToPolynomial K) :=
    HigherReconstruction.D5ActualAffine.nativeD5OriginalWireSurfaceToPolynomial_mono K
  have h := cartesian_still_over_larger (publishedIndependentCompleted_overWire_isPullback K c i hi)
    (originalWireSurfaceToPolynomial K)
  simpa only [publishedIndependentCompletedForgetToOld, publishedCompletionToOriginalPolynomial,
    independentOldRawWireProjection_over_polynomial, Category.assoc] using h

theorem publishedIndependentCompleted_ambient_polynomial_read :
    publishedIndependentCompletedForgetToOld K c i hi ≫ independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K =
      publishedIndependentCompletedContraction K c i hi ≫ publishedCompletionToOriginalPolynomial K c i hi :=
  (publishedIndependentCompleted_over_originalPolynomial_isPullback K c i hi).w

#print axioms publishedIndependentCompleted_over_originalPolynomial_isPullback
#print axioms publishedIndependentCompleted_ambient_polynomial_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedOverPolynomial
