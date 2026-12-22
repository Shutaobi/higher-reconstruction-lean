import HROriginalKMSixArcToDisk
import HROriginalKMSixArcInverseAtlas
import HROriginalKMOriginalArcNativeSquares
import HROriginalKMBaseChangeOpenDescent

/-! The genuine global pullback of the same fixed original six-chart
scheme along the actual five-root affine arc. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcCartesian

open HROriginalSecondSixthGlue HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcToOld HROriginalKMSixArcInverseAtlas
open HROriginalKMSixArcToDisk HROriginalKMOriginalArcNativeSquares HROriginalKMBaseChangeOpenDescent
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t : K)

private theorem oldChart_open (a : Option (Fin 5)) : IsOpenImmersion (originalSixChartOpen K a) := by
  cases a with
  | none => exact literalSixChartIncl_open K none
  | some i => exact literalSixChartIncl_open K (some i)

def originalSixActualOpenCover : Scheme.OpenCover.{0} (literalSixChartScheme K) :=
  Scheme.Cover.mkOfCovers (Option (Fin 5)) (fun a => Spec (originalSixChartRing K a))
    (originalSixChartOpen K) (fun x => by
      obtain ⟨a, z, hz⟩ := literalSixChartCover K x
      cases a with
      | none => exact ⟨none, z, hz⟩
      | some r => exact ⟨some r, z, hz⟩) (oldChart_open K)

def originalSixArcDescentData :
    Data (originalSixActualOpenCover K) (originalSixToCartan K) (originalSixDiskToCartan K t)
      (originalSixArcToOld K t) (originalSixArcToDisk K t) where
  square := originalSixArcToDisk_original_square K t
  chart := arcSixChart K t
  inc := originalSixArcIncl K t
  toOld := originalSixArcChartToOld K t
  restricted := originalSixArcInverseAtlas_isPullback K t
  localPB a := by
    change IsPullback (originalSixArcChartToOld K t a) (originalSixArcIncl K t a ≫ originalSixArcToDisk K t)
      (originalSixChartOpen K a ≫ originalSixToCartan K) (originalSixDiskToCartan K t)
    rw [originalSixArcToDisk_reads, originalSixChartToCartan_reads]
    exact originalChart_arc_native_pullback t (originalSixSurfaceWhole K a)

theorem originalSixArc_global_cartesian :
    IsPullback (originalSixArcToOld K t) (originalSixArcToDisk K t)
      (originalSixToCartan K) (originalSixDiskToCartan K t) :=
  global_isPullback (originalSixArcDescentData K t)

#print axioms originalSixArcDescentData
#print axioms originalSixArc_global_cartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcCartesian
