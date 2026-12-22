import HROriginalKMOriginalArcSmoothChartsDiskRead
import HROriginalKMPublishedIndependentArc
import HROriginalKMSixArcWireCartesian

/-! Actual standard-smooth cover of the independently glued original
pre-completion arc scheme, over the literal formal disk read through
its own contraction. Smooth/regular property classes themselves are
not asserted by this certificate. -/
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentArc HROriginalKMSixArcGlued HROriginalKMSixArcToDisk
open HROriginalKMSixArcWireCartesian HROriginalKMPrincipalRingScheme HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def originalPublishedArcSmoothChartIncl (a : Option (Fin 5)) :
    Spec (originalArcSmoothChartRing K c a) ⟶ publishedIndependentArc K c i hi :=
  (originalArcSmoothChartIso K c a).hom ≫ originalSixArcIncl K c a ≫
    (nativeToPublishedIndependentArc K c i hi).hom

theorem originalPublishedArcSmoothChart_open (a : Option (Fin 5)) :
    IsOpenImmersion (originalPublishedArcSmoothChartIncl K c i hi a) := by
  unfold originalPublishedArcSmoothChartIncl
  letI : IsOpenImmersion (originalSixArcIncl K c a) := originalSixArcIncl_open K c a
  infer_instance

theorem originalPublishedArcSmoothChart_cover (y : publishedIndependentArc K c i hi) :
    ∃ (a : Option (Fin 5)) (x : Spec (originalArcSmoothChartRing K c a)),
      (originalPublishedArcSmoothChartIncl K c i hi a).base x = y := by
  let e := nativeToPublishedIndependentArc K c i hi
  obtain ⟨a, z, hz⟩ := originalSixArcCover K c (e.inv.base y)
  let v := originalArcSmoothChartIso K c a
  refine ⟨a, v.inv.base z, ?_⟩
  have h : v.inv ≫ originalPublishedArcSmoothChartIncl K c i hi a = originalSixArcIncl K c a ≫ e.hom := by
    change v.inv ≫ (v.hom ≫ originalSixArcIncl K c a ≫ e.hom) = _
    rw [Iso.inv_hom_id_assoc]
  calc
    _ = (v.inv ≫ originalPublishedArcSmoothChartIncl K c i hi a).base z := by rw [Scheme.comp_base_apply]
    _ = (originalSixArcIncl K c a ≫ e.hom).base z := congrArg (fun m => m.base z) h
    _ = e.hom.base (e.inv.base y) := by rw [Scheme.comp_base_apply, hz]
    _ = y := congrArg (fun m : publishedIndependentArc K c i hi ⟶ publishedIndependentArc K c i hi =>
      m.base y) e.inv_hom_id

def originalPublishedArcSmoothCover : Scheme.OpenCover.{0} (publishedIndependentArc K c i hi) :=
  Scheme.Cover.mkOfCovers (Option (Fin 5)) (fun a => Spec (originalArcSmoothChartRing K c a))
    (originalPublishedArcSmoothChartIncl K c i hi) (originalPublishedArcSmoothChart_cover K c i hi)
    (originalPublishedArcSmoothChart_open K c i hi)

theorem originalPublishedArcSmoothChart_reads_disk (a : Option (Fin 5)) :
    originalPublishedArcSmoothChartIncl K c i hi a ≫
        (publishedIndependentArcContraction K c i hi ≫ exactSpecMap (affineArcFromDisk c)) =
      Spec.map (originalArcSmoothChartDiskRead K c a) := by
  have h : (nativeToPublishedIndependentArc K c i hi).hom ≫
      (publishedIndependentArcContraction K c i hi ≫ exactSpecMap (affineArcFromDisk c)) =
        originalSixArcToDisk K c := by
    rw [← Category.assoc, nativeToPublishedIndependentArc_reads_contraction, originalSixArcContraction_disk_agrees]
  rw [originalPublishedArcSmoothChartIncl, Category.assoc, Category.assoc, h,
    originalSixArcToDisk_reads, originalArcSmoothChartIso_disk]

#print axioms originalPublishedArcSmoothChart_open
#print axioms originalPublishedArcSmoothChart_cover
#print axioms originalPublishedArcSmoothChart_reads_disk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
