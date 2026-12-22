import HROriginalKMSixArcContraction
import HROriginalKMOriginalArcTensorPushouts

/-! Scalar readbacks on the actual six affine charts. The old
contraction is the original simultaneous-resolution contraction,
then projected to its literal Cartan parameters. The new scalar
is the actual arc contraction followed by its disk projection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixArcContraction HROriginalKMSixArcGlued HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalCartanBase HROriginalKMPrincipalRingScheme
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5SixToActualCartan :=
  (literalSixChartToFirst K ≫ toOriginalHypersurface K) ≫ exactSpecMap (originalBToSurface K)

theorem nativeD5SixToActualCartan_chart (a : Option (Fin 5)) :
    originalSixChartOpen K a ≫ nativeD5SixToActualCartan K =
      exactSpecMap ((originalSixSurfaceWhole K a).comp (originalBToSurface K)) := by
  unfold nativeD5SixToActualCartan
  rw [← Category.assoc, ← originalSixChartRing_actual_projection K a]
  change Spec.map (CommRingCat.ofHom (originalSixSurfaceWhole K a)) ≫
    Spec.map (CommRingCat.ofHom (originalBToSurface K)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

variable (c i : K) (hi : i ^ 2 = -1)

def nativeD5SixArcToActualDisk :=
  originalSixArcContraction K c i hi ≫ exactSpecMap (affineArcFromDisk c)

theorem nativeD5SixArcToActualDisk_chart (a : Option (Fin 5)) :
    originalSixArcIncl K c a ≫ nativeD5SixArcToActualDisk K c i hi =
      exactSpecMap (diskToFirstArcTensor c (originalSixSurfaceWhole K a)) := by
  change originalSixArcIncl K c a ≫
    (originalSixArcContraction K c i hi ≫ exactSpecMap (affineArcFromDisk c)) = _
  rw [← Category.assoc, originalSixArcContraction_reads]
  exact originalSixArcLocalContraction_reads_disk K c i hi a

#print axioms nativeD5SixToActualCartan_chart
#print axioms nativeD5SixArcToActualDisk_chart
end HigherReconstruction.D5ActualAffine
end
