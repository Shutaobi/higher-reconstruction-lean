import HROriginalKMOriginalFirstOffFour
import HROriginalKMOriginalWireOffLiteralFirstCover
import HROriginalKMOffRestrictedCoverSnd

/-! Exact square for the whole first partial resolution over
either original affine section-deviation principal open. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffAffine
open HROriginalFirstWire HROriginalFirstOffFour HROriginalFirstVWireSide
open HROriginalKMOriginalWireArcEquation HROriginalWireOffLiteralFirstCover
open HROriginalKMPrincipalRingScheme HROriginalKMOffRestrictedCover HROriginalKMOffRestrictedCoverSnd HROriginalKMOffOpenIdentityGlue
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (d : Surface c)
variable (hd : d = offSectionDy c ∨ d = offSectionDz c)

abbrev originalOffAffineDomain : Scheme.{u} := Spec (CommRingCat.of (Localization.Away d))

def originalOffAffineToWire : originalOffAffineDomain c d ⟶
    Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  exactPrincipalSpec d ≫ exactSpecMap (wireToAffineArc c i hi)

include hd in
theorem offFirstFour_covers_affine_image (x : originalOffAffineDomain c d) :
    ∃ j, (originalOffAffineToWire c i hi d).base x ∈ Set.range (offFirstIncl K j).base := by
  let p := (exactPrincipalSpec d).base x
  have hp : d ∉ p.asIdeal := by
    change p ∈ (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum (Surface c)))
    rw [← exactPrincipalSpec_range d]
    exact ⟨x, rfl⟩
  have hc : offSectionDy c ∉ p.asIdeal ∨ offSectionDz c ∉ p.asIdeal := by
    rcases hd with e | e
    · exact Or.inl (e ▸ hp)
    · exact Or.inr (e ▸ hp)
  rcases affineWire_actual_section_complement c i hi p hc with ha | hb | hc | he
  · refine ⟨0, ?_⟩
    rw [offFirstIncl, exactPrincipalSpec_range]
    exact ha
  · refine ⟨1, ?_⟩
    rw [offFirstIncl, exactPrincipalSpec_range]
    exact hb
  · refine ⟨2, ?_⟩
    rw [offFirstIncl, exactPrincipalSpec_range]
    exact hc
  · refine ⟨3, ?_⟩
    rw [offFirstIncl, exactPrincipalSpec_range]
    exact he

def offFirstAffineCover : Scheme.OpenCover (originalOffAffineDomain c d) :=
  relativeCutOpenCover (originalOffAffineToWire c i hi d) (offFirstChart K) (offFirstIncl K)
    (offFirstIncl_open K) (offFirstFour_covers_affine_image c i hi d hd)

def offFirstAffineSnd (j : (offFirstAffineCover c i hi d hd).I₀) :
    (offFirstAffineCover c i hi d hd).X j ⟶ offFirstChart K j :=
  relativeCutOpenCover_snd (originalOffAffineToWire c i hi d) (offFirstChart K) (offFirstIncl K)
    (offFirstIncl_open K) (offFirstFour_covers_affine_image c i hi d hd) j

def offFirstAffineLocal (j : (offFirstAffineCover c i hi d hd).I₀) :
    (offFirstAffineCover c i hi d hd).X j ⟶ firstWire K :=
  offFirstAffineSnd c i hi d hd j ≫ offFirstLift K j

theorem offFirstAffineLocal_isPullback (j : (offFirstAffineCover c i hi d hd).I₀) :
    IsPullback (offFirstAffineLocal c i hi d hd j) (𝟙 _) (toOriginalHypersurface K)
      ((offFirstAffineCover c i hi d hd).f j ≫ originalOffAffineToWire c i hi d) := by
  have hw : (offFirstAffineCover c i hi d hd).f j ≫ originalOffAffineToWire c i hi d =
      offFirstAffineSnd c i hi d hd j ≫ offFirstIncl K j :=
    relativeCutOpenCover_snd_commutes (originalOffAffineToWire c i hi d) (offFirstChart K)
      (offFirstIncl K) (offFirstIncl_open K) (offFirstFour_covers_affine_image c i hi d hd) j
  rw [hw]
  exact identityPullback_precomp (offFirstChart_isPullback K j) (offFirstAffineSnd c i hi d hd j)

def originalFirstOffAffineLift : originalOffAffineDomain c d ⟶ firstWire K :=
  glueLocalIdentity (offFirstAffineCover c i hi d hd) (toOriginalHypersurface K)
    (originalOffAffineToWire c i hi d) (offFirstAffineLocal c i hi d hd)
    (offFirstAffineLocal_isPullback c i hi d hd)

theorem originalFirstOffAffine_isPullback :
    IsPullback (originalFirstOffAffineLift c i hi d hd) (𝟙 _) (toOriginalHypersurface K)
      (originalOffAffineToWire c i hi d) :=
  glueLocalIdentity_isPullback _ _ _ _ _

#print axioms offFirstFour_covers_affine_image
#print axioms offFirstAffineLocal_isPullback
#print axioms originalFirstOffAffine_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWireOffAffine
