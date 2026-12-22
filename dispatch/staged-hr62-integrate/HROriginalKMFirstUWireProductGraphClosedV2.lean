import HROriginalKMPrincipalRingScheme
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMOriginalUFirstWireProductClosureIdeal

/-! The literal whole U-frame graph map into the actual first-wire
affine product (all four original projective affine coordinates),
before Pu or V is inverted.  The quotient map is surjective,
and its composition to the before-wire ambient is the exact
original whole graph inclusion.  Independent of the V/Pu cases. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUWireProductGraphClosed

open W4Universal HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance firstUWireClosedBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance firstUWireClosedProduct : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance firstUWireClosedDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance firstUWireClosedRawCut (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

def originalUFrameToWireProduct (f : Fin 4 → Bool) :
    originalRawFrameClosureSpec K false f ⟶ Spec (CommRingCat.of (OriginalWholeUNormalizedAmbient K)) :=
  exactSpecMap (originalUFirstWireProduct_closedProjection K f)

theorem originalUProductGraphProjection_surjective (f : Fin 4 → Bool) :
    Function.Surjective (originalUFirstWireProduct_closedProjection K f) := by
  let I := RingHom.ker (originalWholeUNormalizedGraphRead K f)
  let e := originalWholeURawNormalizedCutEquiv K f
  change Function.Surjective (fun x : OriginalWholeUNormalizedAmbient K => e.symm (Ideal.Quotient.mk I x))
  exact e.symm.surjective.comp Ideal.Quotient.mk_surjective

theorem originalUProduct_graph_reads_raw (f : Fin 4 → Bool) :
    originalUFrameToWireProduct K f ≫ exactSpecMap (originalWholeUNormalizedMap K) =
      originalRawFrameClosureInclusion K false f := by
  have h : (originalUFirstWireProduct_closedProjection K f).comp (originalWholeUNormalizedMap K) =
      ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) :=
    RingHom.ext (originalUFirstWireProduct_closedProjection_read K f)
  change exactSpecMap (originalUFirstWireProduct_closedProjection K f) ≫
    exactSpecMap (originalWholeUNormalizedMap K) = exactSpecMap (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalUProduct_graph_closed (f : Fin 4 → Bool) : Topology.IsClosedEmbedding (originalUFrameToWireProduct K f).base :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective (OriginalRawFrameClosureRing K false f)
    (originalUFirstWireProduct_closedProjection K f) (originalUProductGraphProjection_surjective K f)

#print axioms originalUProductGraphProjection_surjective
#print axioms originalUProduct_graph_reads_raw
#print axioms originalUProduct_graph_closed

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUWireProductGraphClosed
