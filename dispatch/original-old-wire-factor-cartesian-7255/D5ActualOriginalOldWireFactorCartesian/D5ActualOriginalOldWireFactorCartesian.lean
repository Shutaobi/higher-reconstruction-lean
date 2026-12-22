import HROriginalKMIndependentOldRawWireOverPolynomial
import D5ActualOriginalWireSurfacePolynomialMono

/-! The old contraction is the literal base change of its own map
to the original polynomial ambient base, along the actual Wire
quotient immersion. It is not a substitute projection or an
assumed properness instance. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open HROriginalKMOriginalRawAmbientOverPolynomial
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldRawWireProjection_polynomial_isPullback :
    IsPullback (𝟙 (independentOldRawScheme K)) (independentOldRawWireProjection K)
      (independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K)
      (originalWireSurfaceToPolynomial K) := by
  letI : Mono (originalWireSurfaceToPolynomial K) := nativeD5OriginalWireSurfaceToPolynomial_mono K
  have h : 𝟙 (independentOldRawScheme K) ≫
      (independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K) =
        independentOldRawWireProjection K ≫ originalWireSurfaceToPolynomial K :=
    (Category.id_comp _).trans (independentOldRawWireProjection_over_polynomial K).symm
  refine ⟨⟨h⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk h (fun s => s.fst) ?_ ?_ ?_
  · intro s
    exact Category.comp_id s.fst
  · intro s
    apply (cancel_mono (originalWireSurfaceToPolynomial K)).mp
    rw [Category.assoc, independentOldRawWireProjection_over_polynomial]
    exact s.condition
  · intro s m hm _
    exact (Category.comp_id m).symm.trans hm

#print axioms independentOldRawWireProjection_polynomial_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
end
