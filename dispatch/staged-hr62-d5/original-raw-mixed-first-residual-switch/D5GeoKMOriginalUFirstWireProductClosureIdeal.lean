import D5GeoKMMvPolynomialCoefficientKernel
import D5GeoKMUniversalOriginalWholeURawNormalization

/-! In the actual raw u chart the coefficient ideal of the original
first wire is exactly the kernel of the ambient map to the first-wire
product. The existing raw graph ideal pushes forward to the graph
closure ideal within that product, before either Pu or V is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K]

local instance originalUProductKernelAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalUProductKernelNormalizedRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)

theorem originalUFirstWireProduct_projection_kernel :
    RingHom.ker (originalWholeUNormalizedMap K) =
      Ideal.map (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K) (firstUProdWireIdeal K) :=
  (ActualGraphCut.mvPolynomial_coefficient_kernel (Fin 4) (firstURawToChart K)).trans
    (congrArg (Ideal.map (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K))
      (firstURawToChart_ker K))

theorem originalUFirstWireProduct_projection_surjective : Function.Surjective (originalWholeUNormalizedMap K) :=
  MvPolynomial.map_surjective (firstURawToChart K) (firstURawToChart_surjective K)

variable [CharZero K]

theorem originalUFirstWireProduct_graph_comap (f : Fin 4 → Bool) :
    (RingHom.ker (originalWholeUNormalizedGraphRead K f)).comap (originalWholeUNormalizedMap K) =
      RingHom.ker (firstOriginalUFrameCommon_read K f) :=
  (RingHom.comap_ker (originalWholeUNormalizedGraphRead K f) (originalWholeUNormalizedMap K)).trans
    (congrArg RingHom.ker (originalWholeUNormalizedGraphRead_comp K f))

theorem originalUFirstWireProduct_graph_map (f : Fin 4 → Bool) :
    (RingHom.ker (firstOriginalUFrameCommon_read K f)).map (originalWholeUNormalizedMap K) =
      RingHom.ker (originalWholeUNormalizedGraphRead K f) := by
  rw [← originalUFirstWireProduct_graph_comap]
  exact Ideal.map_comap_of_surjective (originalWholeUNormalizedMap K) (originalUFirstWireProduct_projection_surjective K) _

def originalUFirstWireProduct_closedProjection (f : Fin 4 → Bool) :
    OriginalWholeUNormalizedAmbient K →+* ActualGraphCut.Cut (firstOriginalUFrameCommon_read K f) :=
  (originalWholeURawNormalizedCutEquiv K f).symm.toRingHom.comp
    (ActualGraphCut.cutRead (originalWholeUNormalizedGraphRead K f))

theorem originalUFirstWireProduct_closedProjection_kernel (f : Fin 4 → Bool) :
    RingHom.ker (originalUFirstWireProduct_closedProjection K f) =
      RingHom.ker (originalWholeUNormalizedGraphRead K f) := by
  rw [originalUFirstWireProduct_closedProjection, RingHom.ker_comp_of_injective _
    (originalWholeURawNormalizedCutEquiv K f).symm.injective]
  exact Ideal.mk_ker

theorem originalUFirstWireProduct_closedProjection_read (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalUFirstWireProduct_closedProjection K f (originalWholeUNormalizedMap K a) =
      ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) a := by
  let e := originalWholeURawNormalizedCutEquiv K f
  change e.symm (ActualGraphCut.cutRead (originalWholeUNormalizedGraphRead K f) (originalWholeUNormalizedMap K a)) = _
  rw [← originalWholeURawNormalizedCutEquiv_mk, RingEquiv.symm_apply_apply]

#print axioms originalUFirstWireProduct_projection_kernel
#print axioms originalUFirstWireProduct_graph_comap
#print axioms originalUFirstWireProduct_graph_map
#print axioms originalUFirstWireProduct_closedProjection_kernel
#print axioms originalUFirstWireProduct_closedProjection_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
