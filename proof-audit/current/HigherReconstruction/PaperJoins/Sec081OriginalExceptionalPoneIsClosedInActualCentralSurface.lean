import D5ActualPublishedCompletedCentralSurface
import HROriginalKMPublishedCompletedNamedFibreCover
import HROriginalKMClosedVChainBranchGlobalClosed
import HigherReconstruction.D5GeoClosedPoint
import HigherReconstruction.HDModel
import HigherReconstruction.GTActual

/-! The original exceptional projective line as a CLOSED immersion
into the actual completed TWO-dimensional central surface. The
underlying curve is one of the genuine chart-glued κ components,
not a new P¹ chosen independently of the original contraction.
First factor the actual residue through the literal t=0 quotient,
then use the original two actual Cartesian squares. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalPublishedNamedFibre HROriginalPublishedCentralCut HROriginalKMPrincipalRingScheme
open HROriginalKMClosedAdjacentVPair
open HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open HROriginalPublishedIndependentCompleted
open Singular GenericDoubleRoot
universe u
variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

private theorem actualTimeResidueZero81 : residue c (Local.time c)=0 := by
  change residue c (Ideal.Quotient.mk _ (MvPowerSeries.X HigherReconstruction.D5Contact.Formal.V.t))=0
  rw [residue_mk,MvPowerSeries.constantCoeff_X]

private def actualCentralPreimage81 (x : centralRing K) : Local.BaseRing c :=
  Classical.choose (ring_onto c x)

private theorem actualCentralPreimageReads81 (x : centralRing K) :
    overRing c (actualCentralPreimage81 c x)=x :=
  Classical.choose_spec (ring_onto c x)

private theorem actualTimeQuotientRespectsKappa81 {a b : Local.BaseRing c} (h : overRing c a=overRing c b) :
    residue c a=residue c b := by
  obtain ⟨z,hz⟩ := (ring_kernel (c:=c) (a-b)).mp (by rw [map_sub,h,sub_self])
  have e := congrArg (residue c) hz
  rw [map_mul,actualTimeResidueZero81,zero_mul,map_sub] at e
  exact sub_eq_zero.mp e.symm

def originalCentralResidueForSameKappa81 : centralRing K→+*K where
  toFun x := residue c (actualCentralPreimage81 c x)
  map_zero' := (actualTimeQuotientRespectsKappa81 c
    (by rw [actualCentralPreimageReads81,map_zero])).trans (map_zero _)
  map_one' := (actualTimeQuotientRespectsKappa81 c
    (by rw [actualCentralPreimageReads81,map_one])).trans (map_one _)
  map_add' x y := (actualTimeQuotientRespectsKappa81 c
    (by rw [actualCentralPreimageReads81,map_add,actualCentralPreimageReads81,actualCentralPreimageReads81])).trans
      (map_add (residue c) _ _)
  map_mul' x y := (actualTimeQuotientRespectsKappa81 c
    (by rw [actualCentralPreimageReads81,map_mul,actualCentralPreimageReads81,actualCentralPreimageReads81])).trans
      (map_mul (residue c) _ _)

theorem originalCentralResidueForSameKappa_reads_all81 (x : Local.BaseRing c) :
    originalCentralResidueForSameKappa81 c ((timeMap c).q x)=residue c x := by
  change residue c (actualCentralPreimage81 c (overRing c x))=residue c x
  exact actualTimeQuotientRespectsKappa81 c (actualCentralPreimageReads81 c _)

private theorem originalCentralResidueForSameKappa_surjective81 :
    Function.Surjective (originalCentralResidueForSameKappa81 c) := by
  intro a
  refine ⟨(timeMap c).q (Ideal.Quotient.mk _ (MvPowerSeries.C a)),?_⟩
  rw [originalCentralResidueForSameKappa_reads_all81,residue_mk,MvPowerSeries.constantCoeff_C]

private theorem actualCentralKappaBaseFactors81 :
    exactSpecMap (originalCentralResidueForSameKappa81 c) ≫ publishedCompletedCentralBaseMap K c =
      exactSpecMap (residue c) := by
  have h : (originalCentralResidueForSameKappa81 c).comp (timeMap c).q = residue c :=
    RingHom.ext (originalCentralResidueForSameKappa_reads_all81 c)
  rw [publishedCompletedCentralBaseMap,exactSpecMap,exactSpecMap,exactSpecMap,
    ←Spec.map_comp,←CommRingCat.ofHom_comp,h]

/-- The named κ pullback maps into the named time-zero surface. -/
def originalKappaToActualCentralSurface81 :
    publishedCompletedFieldFibre K c i hi (residue c) ⟶ publishedCompletedCentralSurface K c i hi :=
  (publishedCompletedCentralSurface_isPullback K c i hi).lift
    (publishedCompletedFieldFibre_toGraph K c i hi (residue c))
    (publishedCompletedFieldFibre_toField K c i hi (residue c)≫exactSpecMap (originalCentralResidueForSameKappa81 c))
    (by simpa only [Category.assoc,actualCentralKappaBaseFactors81] using
      (publishedCompletedFieldFibre_isPullback K c i hi (residue c)).w)

theorem originalKappaToActualCentralSurface_reads_graph81 :
    originalKappaToActualCentralSurface81 c i hi≫publishedCompletedCentralSurface_toGraph K c i hi =
      publishedCompletedFieldFibre_toGraph K c i hi (residue c) :=
  (publishedCompletedCentralSurface_isPullback K c i hi).lift_fst _ _ _

theorem originalKappaToActualCentralSurface_reads_base81 :
    originalKappaToActualCentralSurface81 c i hi≫publishedCompletedCentralSurface_toCentral K c i hi =
      publishedCompletedFieldFibre_toField K c i hi (residue c)≫exactSpecMap (originalCentralResidueForSameKappa81 c) :=
  (publishedCompletedCentralSurface_isPullback K c i hi).lift_snd _ _ _

theorem originalKappaToActualCentralSurface_isPullback81 :
    IsPullback (originalKappaToActualCentralSurface81 c i hi)
      (publishedCompletedFieldFibre_toField K c i hi (residue c))
      (publishedCompletedCentralSurface_toCentral K c i hi)
      (exactSpecMap (originalCentralResidueForSameKappa81 c)) := by
  have outer : IsPullback (originalKappaToActualCentralSurface81 c i hi≫publishedCompletedCentralSurface_toGraph K c i hi)
      (publishedCompletedFieldFibre_toField K c i hi (residue c))
      (publishedIndependentCompletedContraction K c i hi)
      (exactSpecMap (originalCentralResidueForSameKappa81 c)≫publishedCompletedCentralBaseMap K c) := by
    rw [originalKappaToActualCentralSurface_reads_graph81,actualCentralKappaBaseFactors81]
    exact publishedCompletedFieldFibre_isPullback K c i hi (residue c)
  exact outer.of_right (originalKappaToActualCentralSurface_reads_base81 c i hi)
    (publishedCompletedCentralSurface_isPullback K c i hi)

/-! Stacks 26.8.1, 26.17.6 (Tag 01JU), 26.4.1:
base change of the spectrum of a surjection is closed with
surjective stalk maps. The existing PC library expresses a closed
scheme embedding by these two explicit fields; no optional newer
Mathlib ClosedImmersion object is required. This external input
ranges over arbitrary scalar surjections and Cartesian squares. -/
def NativeClosedScalarPullback81 : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] (q : A→+*B), Function.Surjective q →
    ∀ {X Z : Scheme.{u}} (f : X⟶Spec (CommRingCat.of A))
      (j : Z⟶X) (g : Z⟶Spec (CommRingCat.of B)),
      IsPullback j g f (exactSpecMap q) →
      Topology.IsClosedEmbedding j.base ∧ ∀ z, Function.Surjective (j.stalkMap z).hom

theorem originalKappaToActualCentralSurface_isClosed81 (closedPB : NativeClosedScalarPullback81.{u}) :
    Topology.IsClosedEmbedding (originalKappaToActualCentralSurface81 c i hi).base ∧
      ∀ z, Function.Surjective ((originalKappaToActualCentralSurface81 c i hi).stalkMap z).hom :=
  closedPB (centralRing K) K (originalCentralResidueForSameKappa81 c)
    (originalCentralResidueForSameKappa_surjective81 c)
    (publishedCompletedCentralSurface_toCentral K c i hi)
    (originalKappaToActualCentralSurface81 c i hi)
    (publishedCompletedFieldFibre_toField K c i hi (residue c))
    (originalKappaToActualCentralSurface_isPullback81 c i hi)

def actualCentralOriginalExceptionalPone81 (r : Fin 4) :
    markedP1 K ⟶ publishedCompletedCentralSurface K c i hi :=
  closedVChainBranchToActualFibre K c i hi r≫originalKappaToActualCentralSurface81 c i hi

theorem actualCentralOriginalExceptionalPone_isClosed81 (r : Fin 4) (closedPB : NativeClosedScalarPullback81.{u}) :
    Topology.IsClosedEmbedding (actualCentralOriginalExceptionalPone81 c i hi r).base ∧
      ∀ z, Function.Surjective ((actualCentralOriginalExceptionalPone81 c i hi r).stalkMap z).hom := by
  let a := closedVChainBranchToActualFibre K c i hi r
  let b := originalKappaToActualCentralSurface81 c i hi
  have ha := closedVChainBranch_globallyClosed K c i hi r
  have hb := originalKappaToActualCentralSurface_isClosed81 c i hi closedPB
  refine ⟨hb.1.comp ha,?_⟩
  intro x
  change Function.Surjective ((a.toLRSHom ≫ b.toLRSHom).stalkMap x).hom
  rw [LocallyRingedSpace.stalkMap_comp]
  exact (closedVChainBranch_globalStalkSurjective K c i hi r x).comp (hb.2 (a.base x))

#print axioms originalCentralResidueForSameKappa_reads_all81
#print axioms originalKappaToActualCentralSurface_isPullback81
#print axioms actualCentralOriginalExceptionalPone_isClosed81
end HigherReconstruction.D5ActualAffine
end
