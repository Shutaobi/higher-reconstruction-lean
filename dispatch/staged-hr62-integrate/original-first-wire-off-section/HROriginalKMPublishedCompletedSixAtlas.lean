import HROriginalKMPublishedIndependentCompleted
import HROriginalKMCompletedAffineOverIndependentOld

/-! The exact six named affine charts, now landing in the separately
constructed iterated published scheme. Keep all old-cover arrows,
the actual completed contraction, and both pair projections. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedSixAtlas
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
open HROriginalKMCompletedAffineOverIndependentOld HROriginalKMPullbackTransportInv
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple
open HROriginalKMSixCompletedAffineWirePullbacks
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def publishedCompletedSixIncl (a : Option (Fin 5)) :
    completedSixChart K c i hi a ⟶ publishedIndependentCompleted K c i hi :=
  originalSixCompletedIncl K c i hi a ≫ (nativeToPublishedIndependentCompleted K c i hi).hom

theorem publishedCompletedSixIncl_open (a : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedSixIncl K c i hi a) := by
  letI := originalSixCompletedIncl_open K c i hi a
  unfold publishedCompletedSixIncl
  infer_instance

theorem publishedCompletedSixCover_points (x : publishedIndependentCompleted K c i hi) :
    ∃ (a : Option (Fin 5)) (y : completedSixChart K c i hi a), (publishedCompletedSixIncl K c i hi a).base y = x := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  obtain ⟨a, y, hy⟩ := originalSixCompletedCover K c i hi (e.inv.base x)
  refine ⟨a, y, ?_⟩
  change (originalSixCompletedIncl K c i hi a ≫ e.hom).base y = x
  rw [Scheme.comp_base_apply, hy, ← Scheme.comp_base_apply, Iso.inv_hom_id]
  rfl

def publishedCompletedSixCover : Scheme.OpenCover.{0} (publishedIndependentCompleted K c i hi) :=
  Scheme.Cover.mkOfCovers (Option (Fin 5)) (completedSixChart K c i hi)
    (publishedCompletedSixIncl K c i hi) (publishedCompletedSixCover_points K c i hi)
    (publishedCompletedSixIncl_open K c i hi)

theorem publishedCompletedSixIncl_reads_contraction (a : Option (Fin 5)) :
    publishedCompletedSixIncl K c i hi a ≫ publishedIndependentCompletedContraction K c i hi =
      originalSixCompletedLocalContraction K c i hi a := by
  rw [publishedCompletedSixIncl, Category.assoc, nativeToPublishedIndependentCompleted_reads_contraction,
    originalSixCompletedContraction_reads]

theorem publishedCompletedSixIncl_old_pullback (a : Option (Fin 5)) :
    IsPullback (publishedCompletedSixIncl K c i hi a) (completedSixChartToOld K c i hi a)
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi)
      (originalSixChartIntoIndependentOld K a) := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  have h := completedSixChart_overIndependentOld K c i hi a
  refine h.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, publishedCompletedSixIncl, e]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.comp_id, e, nativeToPublishedIndependentCompleted_reads_old,
      completedSixToIndependentOld]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

theorem publishedCompletedSixPair_pullback (a b : Option (Fin 5)) :
    IsPullback (completedSixF K c i hi a b) (completedSixT K c i hi a b ≫ completedSixF K c i hi b a)
      (publishedCompletedSixIncl K c i hi a) (publishedCompletedSixIncl K c i hi b) := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  refine (originalSixCompletedPairPullbackInGlued K c i hi a b).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, publishedCompletedSixIncl, e]
  · simp only [Iso.refl_hom, Category.id_comp, publishedCompletedSixIncl, e]

#print axioms publishedCompletedSixCover_points
#print axioms publishedCompletedSixIncl_reads_contraction
#print axioms publishedCompletedSixIncl_old_pullback
#print axioms publishedCompletedSixPair_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedSixAtlas
