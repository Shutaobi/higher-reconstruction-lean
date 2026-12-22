import D5ActualOriginalOldSameUOrderedAnchorRange
import D5ActualPublishedClosedFibreOldWindows
import D5ActualOriginalSixPrincipalPairPreimages

/-! The literal old anchors of the fibre atlas have the same principal
pair denominators as the verified native six atlas. This transports
the actual open preimage through the fixed original isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement HROriginalSecondSixthGlue
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open HROriginalKMCompletedAffineOverIndependentOld HROriginalPublishedNamedFibre
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalKappaOldAnchor_open (a : Fin 6) :
    IsOpenImmersion (originalSixChartIntoIndependentOld K (nativeD5SixChartIndex a)) := by
  letI : IsOpenImmersion (originalSixChartOpen K (nativeD5SixChartIndex a)) :=
    nativeD5OriginalSixChartOpen K (nativeD5SixChartIndex a)
  unfold originalSixChartIntoIndependentOld
  infer_instance

theorem nativeD5OriginalKappaOldAnchor_range (a : Fin 6) :
    letI := nativeD5OriginalKappaOldAnchor_open K a
    actualOldKappaChartWindow K (nativeD5SixChartIndex a) =
      (originalSixChartIntoIndependentOld K (nativeD5SixChartIndex a)).opensRange := by
  letI := nativeD5OriginalKappaOldAnchor_open K a
  rfl

theorem nativeD5OriginalKappaOldAnchor_pair_preimage (a b : Fin 6) :
    originalSixChartIntoIndependentOld K (nativeD5SixChartIndex a) ⁻¹ᵁ
        actualOldKappaChartWindow K (nativeD5SixChartIndex b) =
      PrimeSpectrum.basicOpen
        (originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)) := by
  let e := nativeToIndependentOldRawIso K
  let j := originalSixChartOpen K (nativeD5SixChartIndex a)
  let V := nativeD5OriginalSixOrderedAtlas K b
  have hW : actualOldKappaChartWindow K (nativeD5SixChartIndex b) = e.inv ⁻¹ᵁ V := by
    change actualOldKappaChartWindow K (nativeD5SixChartIndex b) =
      (nativeToIndependentOldRawIso K).inv ⁻¹ᵁ nativeD5OriginalSixOrderedAtlas K b
    rw [← nativeD5OriginalOldSameUOldWindow_oneIso]
    apply TopologicalSpace.Opens.ext
    ext y
    change y ∈ Set.range (originalSixChartIntoIndependentOld K (nativeD5SixChartIndex b)).base ↔
      y ∈ nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalSixOrderedAtlas K b)
    exact (nativeD5OriginalOldSameUOldWindow_anchor_range K b y).symm
  rw [hW]
  apply TopologicalSpace.Opens.ext
  ext z
  change e.inv.base ((j ≫ e.hom).base z) ∈ V ↔
    z ∈ PrimeSpectrum.basicOpen
      (originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b))
  have hcancel : e.inv.base (e.hom.base (j.base z)) = j.base z :=
    (Scheme.comp_base_apply e.hom e.inv (j.base z)).symm.trans
      (congrArg (fun f : literalSixChartScheme K ⟶ literalSixChartScheme K => f.base (j.base z))
        e.hom_inv_id)
  rw [Scheme.comp_base_apply, hcancel]
  change z ∈ (originalSixChartOpen K (nativeD5SixChartIndex a) ⁻¹ᵁ
    nativeD5OriginalSixOrderedAtlas K b) ↔ _
  rw [nativeD5OriginalSixPair_preimage]

#print axioms nativeD5OriginalKappaOldAnchor_open
#print axioms nativeD5OriginalKappaOldAnchor_range
#print axioms nativeD5OriginalKappaOldAnchor_pair_preimage
end HigherReconstruction.D5ActualAffine
end
