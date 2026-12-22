import D5ActualPublishedCentralSameOriginalAtlas
import D5ActualOriginalSixPrincipalPairPreimages

/-! Pull back the independent actual old named open along the
already verified native isomorphism. The resulting overlap is the
original actual principal cut in the very same affine anchor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixChartActualPrincipalRings HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5IndependentOldOrderedAtlas_isoPreimage (b : Fin 6) :
    (nativeToIndependentOldRawIso K).hom ⁻¹ᵁ nativeD5IndependentOldOrderedAtlas K b =
      nativeD5OriginalSixOrderedAtlas K b := by
  let e := nativeToIndependentOldRawIso K
  let j := originalSixChartOpen K (nativeD5SixChartIndex b)
  have h : Function.LeftInverse e.inv.base e.hom.base := by
    intro x
    have ex := congrArg (fun f : literalSixChartScheme K ⟶ literalSixChartScheme K => f.base x) e.hom_inv_id
    simpa only [Scheme.comp_base_apply] using ex
  apply SetLike.coe_injective
  ext x
  change e.hom.base x ∈ Set.range (j ≫ e.hom).base ↔ x ∈ Set.range j.base
  constructor
  · rintro ⟨y, hy⟩
    rw [Scheme.comp_base_apply] at hy
    exact ⟨y, h.injective hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (Scheme.comp_base_apply j e.hom y).trans (congrArg e.hom.base hy)⟩

theorem nativeD5IndependentOldOrderedPair_principal (a b : Fin 6) :
    independentOldWireSixIncl K (nativeD5SixChartIndex a) ⁻¹ᵁ nativeD5IndependentOldOrderedAtlas K b =
      PrimeSpectrum.basicOpen
        (originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)) := by
  change originalSixChartOpen K (nativeD5SixChartIndex a) ⁻¹ᵁ
    ((nativeToIndependentOldRawIso K).hom ⁻¹ᵁ nativeD5IndependentOldOrderedAtlas K b) = _
  rw [nativeD5IndependentOldOrderedAtlas_isoPreimage]
  exact nativeD5OriginalSixPair_preimage K a b

#print axioms nativeD5IndependentOldOrderedAtlas_isoPreimage
#print axioms nativeD5IndependentOldOrderedPair_principal
end HigherReconstruction.D5ActualAffine
end
