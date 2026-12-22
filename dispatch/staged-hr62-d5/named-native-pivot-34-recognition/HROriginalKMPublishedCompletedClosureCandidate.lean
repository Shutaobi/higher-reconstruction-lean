import HROriginalKMPublishedRawCompletedDyFrameOpen
import HROriginalKMPublishedCompletedGraphClosed
import HROriginalKMAffineSpecRead

/-! An actual closed candidate in the actual completed original ambient,
specified by its inverse-image quotients on the existing 32 affine
charts. A factorization of exactly the D(dy) graph gives the concrete
ring reads on each actual dense affine restriction. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead HROriginalKMMarkedAffineProduct
open HROriginalPublishedIndependentCompleted HROriginalPublishedRawFrameCompletedAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev completedClosureCandidateCut (I : Ideal (PublishedCompletedPolynomialFrameRing (Local.BaseRing c))) :
    Scheme.{u} :=
  Spec (CommRingCat.of (PublishedCompletedPolynomialFrameRing (Local.BaseRing c) ⧸ I))

def completedClosureCandidateCutMap (I : Ideal (PublishedCompletedPolynomialFrameRing (Local.BaseRing c))) :
    completedClosureCandidateCut c I ⟶ markedAffine (Local.BaseRing c) (Option (Fin 4)) :=
  exactSpecMap (Ideal.Quotient.mk I)

structure PublishedCompletedClosureCandidate {Z : Scheme.{u}}
    (j : Z ⟶ completedOriginalAmbient K c i hi) where
  ideal : OriginalPublishedFrameIndex → Ideal (PublishedCompletedPolynomialFrameRing (Local.BaseRing c))
  chart : ∀ a, completedClosureCandidateCut c (ideal a) ⟶ Z
  cartesian : ∀ a, IsPullback (chart a) (completedClosureCandidateCutMap c (ideal a)) j
    (completedOriginalAmbientIncl K c i hi a)

theorem publishedCompletedRawDyFrameToOpen_ambient (a : OriginalPublishedFrameIndex) :
    (publishedCompletedRawDyFrameToOpen K c i hi a ≫ (publishedCompletedDySourceOpen K c i hi).ι) ≫
      publishedCompletedIntoAmbient K c i hi =
      exactSpecMap (publishedCompletedRawDyDenseRead K c i hi a) ≫
        completedOriginalAmbientIncl K c i hi a := by
  rw [publishedCompletedRawDyFrameToOpen_inclusion, Category.assoc,
    (publishedCompletedChart_over_completed_ambient K c i hi a).w, ← Category.assoc,
    publishedCompletedRawDyFrameIntoChart_ambient]

variable {K c i hi} {Z : Scheme.{u}} {j : Z ⟶ completedOriginalAmbient K c i hi}
variable (C : PublishedCompletedClosureCandidate K c i hi j)
variable (v : (publishedCompletedDySourceOpen K c i hi) ⟶ Z)
variable (hv : v ≫ j = (publishedCompletedDySourceOpen K c i hi).ι ≫
  publishedCompletedIntoAmbient K c i hi)

def publishedCompletedClosureDenseChartToCandidate (a : OriginalPublishedFrameIndex) :
    publishedCompletedRawDyFrame K c i hi a ⟶ completedClosureCandidateCut c (C.ideal a) :=
  (C.cartesian a).lift (publishedCompletedRawDyFrameToOpen K c i hi a ≫ v)
    (exactSpecMap (publishedCompletedRawDyDenseRead K c i hi a)) (by
      rw [Category.assoc, hv, ← Category.assoc, publishedCompletedRawDyFrameToOpen_ambient])

theorem publishedCompletedClosureDenseChartToCandidate_reads (a : OriginalPublishedFrameIndex) :
    publishedCompletedClosureDenseChartToCandidate C v hv a ≫
      completedClosureCandidateCutMap c (C.ideal a) =
        exactSpecMap (publishedCompletedRawDyDenseRead K c i hi a) :=
  (C.cartesian a).lift_snd _ _ _

def publishedCompletedClosureCandidateDenseRead (a : OriginalPublishedFrameIndex) :
    PublishedCompletedPolynomialFrameRing (Local.BaseRing c) ⧸ C.ideal a →+*
      PublishedCompletedDenseFrameRing K c i hi a :=
  (nativeSpecMapRead (publishedCompletedClosureDenseChartToCandidate C v hv a)).hom

theorem publishedCompletedClosureCandidateDenseRead_ambient (a : OriginalPublishedFrameIndex) :
    (publishedCompletedClosureCandidateDenseRead C v hv a).comp (Ideal.Quotient.mk (C.ideal a)) =
      publishedCompletedRawDyDenseRead K c i hi a := by
  have h := congrArg
    (fun z : publishedCompletedRawDyFrame K c i hi a ⟶ markedAffine (Local.BaseRing c) (Option (Fin 4)) =>
      nativeSpecMapRead z)
    (publishedCompletedClosureDenseChartToCandidate_reads C v hv a)
  change nativeSpecMapRead (publishedCompletedClosureDenseChartToCandidate C v hv a ≫
    completedClosureCandidateCutMap c (C.ideal a)) = nativeSpecMapRead
      (exactSpecMap (publishedCompletedRawDyDenseRead K c i hi a)) at h
  rw [nativeSpecMapRead_comp, completedClosureCandidateCutMap, exactSpecMap, nativeSpecMapRead_specMap,
    exactSpecMap, nativeSpecMapRead_specMap] at h
  exact congrArg (fun z => z.hom) h

#print axioms publishedCompletedRawDyFrameToOpen_ambient
#print axioms publishedCompletedClosureDenseChartToCandidate_reads
#print axioms publishedCompletedClosureCandidateDenseRead_ambient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
