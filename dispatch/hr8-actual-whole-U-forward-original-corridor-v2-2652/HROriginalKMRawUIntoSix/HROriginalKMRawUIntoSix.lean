import HROriginalKMRawULandingPieces
import HROriginalKMRawUCoverNative
import HROriginalKMOpenCoverEmbedding

/-! The entire actual raw U-frame glues its literal two open pieces
to an open part of the same native six-chart scheme. The source
and target have the very same dense common intersection. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUIntoSix

open HROriginalKMRawULandingPieces HROriginalKMRawUCoverNative HROriginalKMRawUTwoOpenOverlap
open HROriginalKMRawUVDenseNative HROriginalKMRawUCoverNativeOpens HROriginalSecondSixthGlue
open HROriginalKMPullbackTransportInv HROriginalKMOpenCoverEmbedding
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

def rawUCoverLanding : (a : Bool) → actualRawUCoverChart K f a ⟶ literalSixChartScheme K
  | false => actualRawUVLanding K f
  | true => actualRawUPuLanding K f

theorem rawUCoverLanding_open (a : Bool) : IsOpenImmersion (rawUCoverLanding K f a) := by
  cases a
  · exact actualRawUVLanding_open K f
  · exact actualRawUPuLanding_open K f

attribute [local instance] actualRawUCoverIncl_open

private theorem pullback_of_same_source_and_target {P A B X Y : Scheme.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {j : A ⟶ X} {k : B ⟶ X} [HasPullback j k]
    {j' : A ⟶ Y} {k' : B ⟶ Y}
    (hs : IsPullback a b j k) (ht : IsPullback a b j' k') :
    IsPullback (pullback.fst j k) (pullback.snd j k) j' k' := by
  refine pullback_transport_from_inverse ht hs.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← hs.isoPullback_hom_fst, Iso.inv_hom_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← hs.isoPullback_hom_snd, Iso.inv_hom_id_assoc]
  · simp
  · simp

private theorem self_pieces (a : Bool) :
    IsPullback (pullback.fst (actualRawUCoverIncl K f a) (actualRawUCoverIncl K f a))
      (pullback.snd (actualRawUCoverIncl K f a) (actualRawUCoverIncl K f a))
      (rawUCoverLanding K f a) (rawUCoverLanding K f a) := by
  letI := rawUCoverLanding_open K f a
  have hs : IsPullback (𝟙 (actualRawUCoverChart K f a)) (𝟙 (actualRawUCoverChart K f a))
      (actualRawUCoverIncl K f a) (actualRawUCoverIncl K f a) := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  have ht : IsPullback (𝟙 (actualRawUCoverChart K f a)) (𝟙 (actualRawUCoverChart K f a))
      (rawUCoverLanding K f a) (rawUCoverLanding K f a) := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  exact pullback_of_same_source_and_target hs ht

theorem actualRawUTargetOverlap_all (a b : Bool) :
    IsPullback (pullback.fst (actualRawUCoverIncl K f a) (actualRawUCoverIncl K f b))
      (pullback.snd (actualRawUCoverIncl K f a) (actualRawUCoverIncl K f b))
      (rawUCoverLanding K f a) (rawUCoverLanding K f b) := by
  cases a <;> cases b
  · exact self_pieces K f false
  · exact pullback_of_same_source_and_target (actualRawUVPu_nativeOverlap K f) (actualRawUTargetOverlap K f)
  · exact pullback_of_same_source_and_target (actualRawUVPu_nativeOverlap K f).flip (actualRawUTargetOverlap K f).flip
  · exact self_pieces K f true

def actualRawUIntoSix : originalRawFrameClosureSpec K false f ⟶ literalSixChartScheme K :=
  (actualRawUCover K f).glueMorphisms (rawUCoverLanding K f) (fun a b => (actualRawUTargetOverlap_all K f a b).w)

theorem actualRawUIntoSix_reads (a : Bool) :
    actualRawUCoverIncl K f a ≫ actualRawUIntoSix K f = rawUCoverLanding K f a :=
  (actualRawUCover K f).ι_glueMorphisms _ _ a

theorem actualRawUIntoSix_open : IsOpenImmersion (actualRawUIntoSix K f) :=
  openImmersion_of_open_cover_overlaps (actualRawUCover K f) (actualRawUIntoSix K f)
    (rawUCoverLanding K f) (actualRawUIntoSix_reads K f) (rawUCoverLanding_open K f) (actualRawUTargetOverlap_all K f)

#print axioms actualRawUTargetOverlap_all
#print axioms actualRawUIntoSix_reads
#print axioms actualRawUIntoSix_open

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUIntoSix
