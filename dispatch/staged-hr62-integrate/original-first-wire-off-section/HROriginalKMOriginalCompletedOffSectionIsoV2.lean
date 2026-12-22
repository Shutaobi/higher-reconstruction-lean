import HROriginalKMOffRestrictionIso
import HROriginalKMOriginalSixOffAffine
import D5ActualCompletedFullSectionPrincipalBaseChange
import D5ActualOriginalOffSectionAffineCoordinates

/-! The actual completed original contraction is an isomorphism
on the entire open complement D(dy) ∪ D(dz), not merely at the
two closed-fiber points or after reading the section values. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedOffSectionIso
open HigherReconstruction.D5ActualAffine
open HROriginalKMPrincipalRingScheme HROriginalSixOffAffine HROriginalKMSixCompletedContraction
open HROriginalKMOffRestrictionIso HROriginalKMSixCompletedGlued
universe u
variable {K : Type u} [Field K]

def originalCompletedOffSectionOpen (c : K) : (Spec (CommRingCat.of (Local.BaseRing c))).Opens :=
  PrimeSpectrum.basicOpen (Local.dy c) ⊔ PrimeSpectrum.basicOpen (Local.dz c)

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private def originalOffCompletedDen : Bool → Local.BaseRing c
  | false => Local.dy c
  | true => Local.dz c

private abbrev originalOffCompletedDomain (b : Bool) : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.Away (originalOffCompletedDen c b)))

private def originalOffCompletedIncl (b : Bool) : originalOffCompletedDomain c b ⟶
    Spec (CommRingCat.of (Local.BaseRing c)) :=
  exactPrincipalSpec (originalOffCompletedDen c b)

omit [CharZero K] in
private theorem originalCompletedOffSectionCovered (x : originalCompletedOffSectionOpen c) :
    (originalCompletedOffSectionOpen c).ι.base x ∈ ⋃ b : Bool, Set.range (originalOffCompletedIncl c b).base := by
  have h : x.val ∈ (PrimeSpectrum.basicOpen (Local.dy c) : Set (PrimeSpectrum (Local.BaseRing c))) ∨
      x.val ∈ (PrimeSpectrum.basicOpen (Local.dz c) : Set (PrimeSpectrum (Local.BaseRing c))) := x.prop
  apply Set.mem_iUnion.mpr
  rcases h with hy | hz
  · refine ⟨false, ?_⟩
    rw [Scheme.Opens.ι_base_apply, originalOffCompletedIncl, exactPrincipalSpec_range]
    exact hy
  · refine ⟨true, ?_⟩
    rw [Scheme.Opens.ι_base_apply, originalOffCompletedIncl, exactPrincipalSpec_range]
    exact hz

theorem originalSixCompleted_contraction_offSection_isIso :
    IsIso ((originalSixCompletedContraction K c i hi) ∣_ originalCompletedOffSectionOpen c) := by
  have hy := nativeD5Completed_fullSection_on_actual_principal K c i hi (offSectionDy c)
    (originalSixArcOffDyLift c i hi) (originalSixArcOffDy_isPullback c i hi)
  have hz := nativeD5Completed_fullSection_on_actual_principal K c i hi (offSectionDz c)
    (originalSixArcOffDzLift c i hi) (originalSixArcOffDz_isPullback c i hi)
  have hoy : ∃ s : originalOffCompletedDomain c false ⟶ originalSixCompletedGlued K c i hi,
      IsPullback s (𝟙 _) (originalSixCompletedContraction K c i hi) (originalOffCompletedIncl c false) := by
    have h : ∃ s : Spec (CommRingCat.of (Localization.Away (morphism c (offSectionDy c)))) ⟶
        originalSixCompletedGlued K c i hi,
        IsPullback s (𝟙 _) (originalSixCompletedContraction K c i hi)
          (nativeSpecPrincipalImmersion (CommRingCat.of (Local.BaseRing c)) (morphism c (offSectionDy c))) := by
      obtain ⟨s, _, h⟩ := hy
      exact ⟨s, h⟩
    rw [morphism_offSectionDy c] at h
    exact h
  have hoz : ∃ s : originalOffCompletedDomain c true ⟶ originalSixCompletedGlued K c i hi,
      IsPullback s (𝟙 _) (originalSixCompletedContraction K c i hi) (originalOffCompletedIncl c true) := by
    have h : ∃ s : Spec (CommRingCat.of (Localization.Away (morphism c (offSectionDz c)))) ⟶
        originalSixCompletedGlued K c i hi,
        IsPullback s (𝟙 _) (originalSixCompletedContraction K c i hi)
          (nativeSpecPrincipalImmersion (CommRingCat.of (Local.BaseRing c)) (morphism c (offSectionDz c))) := by
      obtain ⟨s, _, h⟩ := hz
      exact ⟨s, h⟩
    rw [morphism_offSectionDz c] at h
    exact h
  obtain ⟨sy, hsy⟩ := hoy
  obtain ⟨sz, hsz⟩ := hoz
  let s : (b : Bool) → originalOffCompletedDomain c b ⟶ originalSixCompletedGlued K c i hi :=
    fun b => match b with | false => sy | true => sz
  apply actualRestrictionIso_of_covered_principal_squares (originalSixCompletedContraction K c i hi)
    (originalCompletedOffSectionOpen c) (originalOffCompletedDomain c) (originalOffCompletedIncl c)
    (fun b => exactPrincipalSpec_open (originalOffCompletedDen c b))
    (originalCompletedOffSectionCovered c) s
  intro b
  cases b
  · exact hsy
  · exact hsz

#print axioms originalCompletedOffSectionOpen
#print axioms originalSixCompleted_contraction_offSection_isIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedOffSectionIso
