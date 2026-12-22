import HROriginalKMPublishedIndependentArc
import HROriginalKMPullbackTransportInv

/-! Complete the actual independent affine-arc target, not the
Cartan base. The independently chosen X_c is the iterated native
pullback, without re-forming any dense graph kernel after base
change. The native six-chart model has the same two projections. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentCompleted
open HROriginalPublishedIndependentArc HROriginalKMIndependentOldRawAtlas
open HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc HROriginalKMSixCompletedGlued
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedCartesian HROriginalKMOriginalWireArcEquation
open HROriginalKMPrincipalRingScheme HROriginalKMPullbackTransportInv
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local notation "a" => publishedIndependentArcContraction K c i hi
local notation "q" => originalSixCompletedAdicMap K c

theorem originalSixCompleted_over_publishedIndependentArc :
    IsPullback (originalSixCompletedToArc K c i hi ≫ (nativeToPublishedIndependentArc K c i hi).hom)
      (originalSixCompletedContraction K c i hi) a q := by
  let e := nativeToPublishedIndependentArc K c i hi
  refine pullback_transport_from_inverse (originalSixCompleted_global_cartesian K c i hi)
    (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, e]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← nativeToPublishedIndependentArc_reads_contraction K c i hi]
    exact Iso.inv_hom_id_assoc e _
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

local instance publishedIndependentCompleted_hasPullback : HasPullback a q := by
  let h := originalSixCompleted_over_publishedIndependentArc K c i hi
  exact ⟨⟨⟨PullbackCone.mk _ _ h.w, h.isLimit⟩⟩⟩

abbrev publishedIndependentCompleted : Scheme.{u} := pullback a q

def publishedIndependentCompletedToArc := pullback.fst a q

def publishedIndependentCompletedContraction := pullback.snd a q

def nativeToPublishedIndependentCompleted :
    originalSixCompletedGlued K c i hi ≅ publishedIndependentCompleted K c i hi :=
  (originalSixCompleted_over_publishedIndependentArc K c i hi).isoPullback

theorem nativeToPublishedIndependentCompleted_reads_arc :
    (nativeToPublishedIndependentCompleted K c i hi).hom ≫ publishedIndependentCompletedToArc K c i hi =
      originalSixCompletedToArc K c i hi ≫ (nativeToPublishedIndependentArc K c i hi).hom :=
  (originalSixCompleted_over_publishedIndependentArc K c i hi).isoPullback_hom_fst

theorem nativeToPublishedIndependentCompleted_reads_contraction :
    (nativeToPublishedIndependentCompleted K c i hi).hom ≫ publishedIndependentCompletedContraction K c i hi =
      originalSixCompletedContraction K c i hi :=
  (originalSixCompleted_over_publishedIndependentArc K c i hi).isoPullback_hom_snd

theorem nativeToPublishedIndependentCompleted_reads_old :
    (nativeToPublishedIndependentCompleted K c i hi).hom ≫
      publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi =
      originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom := by
  rw [← Category.assoc, nativeToPublishedIndependentCompleted_reads_arc,
    Category.assoc, nativeToPublishedIndependentArc_reads_old]

theorem publishedIndependentCompleted_isPullback :
    IsPullback (publishedIndependentCompletedToArc K c i hi) (publishedIndependentCompletedContraction K c i hi) a q :=
  IsPullback.of_hasPullback a q

theorem publishedIndependentCompleted_overWire_isPullback :
    IsPullback (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi)
      (publishedIndependentCompletedContraction K c i hi) (independentOldRawWireProjection K)
      (originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi)) :=
  (publishedIndependentCompleted_isPullback K c i hi).paste_horiz (publishedIndependentArc_isPullback K c i hi)

#print axioms originalSixCompleted_over_publishedIndependentArc
#print axioms nativeToPublishedIndependentCompleted_reads_arc
#print axioms nativeToPublishedIndependentCompleted_reads_contraction
#print axioms nativeToPublishedIndependentCompleted_reads_old
#print axioms publishedIndependentCompleted_isPullback
#print axioms publishedIndependentCompleted_overWire_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentCompleted
