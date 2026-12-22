import HROriginalKMOriginalSecondOffEightCover
import HROriginalKMOriginalFirstWireOffAffine

/-! The whole original second resolution over either literal affine
section open. Both sets of native intersections have been construed
in the original schemes, with all local maps honest pullbacks. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondWireOffAffine
open HROriginalFirstWire HROriginalSecondSixthGlue
open HROriginalFirstWireOffAffine HROriginalSecondOffEight HROriginalSecondOffEightCover
open HROriginalKMPrincipalRingScheme HROriginalKMOffRestrictedCover HROriginalKMOffRestrictedCoverSnd HROriginalKMOffOpenIdentityGlue
open HROriginalKMOriginalWireArcEquation
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (d : Surface c)
variable (hd : d = offSectionDy c ∨ d = offSectionDz c)
local notation "T" => originalOffAffineDomain c d
local notation "f₁" => originalFirstOffAffineLift c i hi d hd

omit [CharZero K] in
include hd in
theorem offAffine_principal_avoids (x : T) :
    offSectionDy c ∉ ((exactPrincipalSpec d).base x).asIdeal ∨
    offSectionDz c ∉ ((exactPrincipalSpec d).base x).asIdeal := by
  have h : d ∉ ((exactPrincipalSpec d).base x).asIdeal := by
    change (exactPrincipalSpec d).base x ∈ (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum (Surface c)))
    rw [← exactPrincipalSpec_range d]
    exact ⟨x, rfl⟩
  exact hd.elim (fun e => Or.inl (e ▸ h)) (fun e => Or.inr (e ▸ h))

theorem offSecondAffine_cover_image (x : T) :
    ∃ j, (originalFirstOffAffineLift c i hi d hd).base x ∈ Set.range (originalSecondOffOpen K j).base := by
  have hw : f₁ ≫ toOriginalHypersurface K =
      exactPrincipalSpec d ≫ exactSpecMap (wireToAffineArc c i hi) := by
    simpa only [Category.id_comp, originalOffAffineToWire] using (originalFirstOffAffine_isPullback c i hi d hd).w
  exact offSecondEight_covers_affine_image c i hi f₁ (exactPrincipalSpec d) hw
    (offAffine_principal_avoids c d hd) x

def offSecondAffineCover : Scheme.OpenCover T :=
  relativeCutOpenCover f₁ (originalSecondOffDomain K) (originalSecondOffOpen K)
    (originalSecondOffOpen_isOpen K) (offSecondAffine_cover_image c i hi d hd)

def offSecondAffineSnd (j : (offSecondAffineCover c i hi d hd).I₀) :
    (offSecondAffineCover c i hi d hd).X j ⟶ originalSecondOffDomain K j :=
  relativeCutOpenCover_snd f₁ (originalSecondOffDomain K) (originalSecondOffOpen K)
    (originalSecondOffOpen_isOpen K) (offSecondAffine_cover_image c i hi d hd) j

def offSecondAffineLocal (j : (offSecondAffineCover c i hi d hd).I₀) :
    (offSecondAffineCover c i hi d hd).X j ⟶ literalSixChartScheme K :=
  offSecondAffineSnd c i hi d hd j ≫ originalSecondOffLift K j

theorem offSecondAffineLocal_isPullback (j : (offSecondAffineCover c i hi d hd).I₀) :
    IsPullback (offSecondAffineLocal c i hi d hd j) (𝟙 _) (literalSixChartToFirst K)
      ((offSecondAffineCover c i hi d hd).f j ≫ f₁) := by
  have hw : (offSecondAffineCover c i hi d hd).f j ≫ f₁ =
      offSecondAffineSnd c i hi d hd j ≫ originalSecondOffOpen K j :=
    relativeCutOpenCover_snd_commutes f₁ (originalSecondOffDomain K) (originalSecondOffOpen K)
      (originalSecondOffOpen_isOpen K) (offSecondAffine_cover_image c i hi d hd) j
  rw [hw]
  exact identityPullback_precomp (originalSecondOffPiece_isPullback K j) (offSecondAffineSnd c i hi d hd j)

def originalSecondOffAffineLift : T ⟶ literalSixChartScheme K :=
  glueLocalIdentity (offSecondAffineCover c i hi d hd) (literalSixChartToFirst K)
    f₁ (offSecondAffineLocal c i hi d hd) (offSecondAffineLocal_isPullback c i hi d hd)

theorem originalSecondOffAffine_isPullback :
    IsPullback (originalSecondOffAffineLift c i hi d hd) (𝟙 _)
      (literalSixChartToFirst K) f₁ :=
  glueLocalIdentity_isPullback _ _ _ _ _

#print axioms offSecondAffine_cover_image
#print axioms offSecondAffineLocal_isPullback
#print axioms originalSecondOffAffine_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondWireOffAffine
