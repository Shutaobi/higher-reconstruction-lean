import D5GeoKMMvPolynomialCoefficientKernel
import D5GeoKMUniversalOriginalWholeRawVPivotCover

/-! Literal v first-wire product, with its original lower incidence
ideal and all four product variables. Reuse the strictly verified
whole v comap; the new graph ideal equality is its forward image in
the actual first-wire product, not a localization of the raw source. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalVProductKernelAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalVProductKernelNormalizedRing : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance originalVProductRawCutRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

omit [CharZero K] in
theorem originalVFirstWireProduct_projection_surjective : Function.Surjective (firstVWholeRawFrameNormalizedMap K) :=
  MvPolynomial.map_surjective (firstVRawToOldV K) (firstVRawToChart_surjective K)

omit [CharZero K] in
theorem originalVFirstWireProduct_projection_kernel :
    RingHom.ker (firstVWholeRawFrameNormalizedMap K) =
      Ideal.map (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K) (firstVProdWireIdeal K) :=
  (ActualGraphCut.mvPolynomial_coefficient_kernel (Fin 4) (firstVRawToOldV K)).trans
    (congrArg (Ideal.map (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K))
      (firstVRawToChart_ker K))

theorem originalVFirstWireProduct_graph_map (f : Fin 4 → Bool) :
    (RingHom.ker (firstOriginalVFrameCommon_read K f)).map (firstVWholeRawFrameNormalizedMap K) =
      RingHom.ker (actualOriginalVFrameRead K f) := by
  rw [firstVWholeRawDense_original_common_kernel]
  exact Ideal.map_comap_of_surjective (firstVWholeRawFrameNormalizedMap K)
    (originalVFirstWireProduct_projection_surjective K) _

def originalVFirstWireProduct_closedProjection (f : Fin 4 → Bool) :
    ResidualAmbient K →+* OriginalRawFrameClosureRing K true f :=
  (originalWholeRawVNormalizedEquiv K f).symm.toRingHom.comp (ActualGraphCut.cutRead (actualOriginalVFrameRead K f))

theorem originalVFirstWireProduct_closedProjection_kernel (f : Fin 4 → Bool) :
    RingHom.ker (originalVFirstWireProduct_closedProjection K f) =
      RingHom.ker (actualOriginalVFrameRead K f) := by
  rw [originalVFirstWireProduct_closedProjection, RingHom.ker_comp_of_injective _
    (originalWholeRawVNormalizedEquiv K f).symm.injective]
  exact Ideal.mk_ker

theorem originalVFirstWireProduct_closedProjection_read (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalVFirstWireProduct_closedProjection K f (firstVWholeRawFrameNormalizedMap K a) =
      ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a := by
  let e := originalWholeRawVNormalizedEquiv K f
  change e.symm (ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (firstVWholeRawFrameNormalizedMap K a)) = _
  rw [← originalWholeRawVNormalizedEquiv_mk, RingEquiv.symm_apply_apply]

#print axioms originalVFirstWireProduct_projection_kernel
#print axioms originalVFirstWireProduct_graph_map
#print axioms originalVFirstWireProduct_closedProjection_kernel
#print axioms originalVFirstWireProduct_closedProjection_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
