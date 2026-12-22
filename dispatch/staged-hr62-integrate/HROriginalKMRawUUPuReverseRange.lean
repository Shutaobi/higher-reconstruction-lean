import HROriginalKMRawUPreimageSixth
import D5GeoKMOriginalRawUUPuReverseRange

/-! Actual U/U reverse containment on the sixth branch. Pull both
points to their own original Pu chart and compare their images in the
single sixth affine scheme; no point lifting through a dense open. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUUPuReverseRange

open UniversalResidual HROriginalSecondSixthGlue
open HROriginalKMRawUIntoSix HROriginalKMRawULandingPieces HROriginalKMRawUCoverNativeOpens
open HROriginalKMRawUPreimageSixth HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem rawUU_reverse_on_sixth (f g : Fin 4 → Bool)
    (x : originalRawFrameClosureSpec K false f) (y : originalRawFrameClosureSpec K false g)
    (h : (actualRawUIntoSix K f).base x = (actualRawUIntoSix K g).base y)
    (hx : (actualRawUIntoSix K f).base x ∈ Set.range (literalSixChartIncl K none).base) :
    x ∈ PrimeSpectrum.basicOpen (rawSameSideDen K false f (originalVFrameDiff f g)) := by
  have hy : (actualRawUIntoSix K g).base y ∈ Set.range (literalSixChartIncl K none).base := h ▸ hx
  have x₁ : x ∈ Set.range (actualRawUPuIncl K f).base := (rawU_sixth_range K f).symm ▸ hx
  have y₁ : y ∈ Set.range (actualRawUPuIncl K g).base := (rawU_sixth_range K g).symm ▸ hy
  obtain ⟨p, hp⟩ := x₁
  obtain ⟨q, hq⟩ := y₁
  let j := literalSixChartIncl K none
  letI : IsOpenImmersion j := literalSixChartIncl_open K none
  have he : (actualRawUPuToSixth K f).base p = (actualRawUPuToSixth K g).base q := by
    apply j.isOpenEmbedding.injective
    change ((actualRawUPuToSixth K f ≫ j).base p) = ((actualRawUPuToSixth K g ≫ j).base q)
    change (actualRawUPuLanding K f).base p = (actualRawUPuLanding K g).base q
    rw [← actualRawUIntoSix_reads K f true, ← actualRawUIntoSix_reads K g true,
      Scheme.comp_base_apply, Scheme.comp_base_apply]
    change (actualRawUIntoSix K f).base ((actualRawUPuIncl K f).base p) =
      (actualRawUIntoSix K g).base ((actualRawUPuIncl K g).base q)
    rw [hp, hq]
    exact h
  rw [← hp]
  exact originalRawUUPu_reverseRange K f g p q he

#print axioms rawUU_reverse_on_sixth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUUPuReverseRange
