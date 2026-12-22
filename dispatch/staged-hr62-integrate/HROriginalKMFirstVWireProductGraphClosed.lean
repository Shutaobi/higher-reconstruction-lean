import HROriginalKMPrincipalRingScheme
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMOriginalVFirstWireProductClosureIdeal

/-! The literal whole V-frame graph map into the actual first-wire
affine product (all four original projective affine coordinates),
before Pu or V is inverted.  The quotient map is surjective,
and its composition to the before-wire ambient is the exact
original whole graph inclusion.  Independent of the U/Pu cases. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstVWireProductGraphClosed

open W4Universal UniversalResidual HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance firstVWireClosedBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance firstVWireClosedProduct : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance firstVWireClosedDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance firstVWireClosedRawCut (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

def originalVFrameToWireProduct (f : Fin 4 → Bool) :
    originalRawFrameClosureSpec K true f ⟶ Spec (CommRingCat.of (ResidualAmbient K)) :=
  exactSpecMap (originalVFirstWireProduct_closedProjection K f)

theorem originalVProductGraphProjection_surjective (f : Fin 4 → Bool) :
    Function.Surjective (originalVFirstWireProduct_closedProjection K f) := by
  let I := RingHom.ker (actualOriginalVFrameRead K f)
  let e := originalWholeRawVNormalizedEquiv K f
  change Function.Surjective (fun x : ResidualAmbient K => e.symm (Ideal.Quotient.mk I x))
  exact e.symm.surjective.comp Ideal.Quotient.mk_surjective

theorem originalVProduct_graph_reads_raw (f : Fin 4 → Bool) :
    originalVFrameToWireProduct K f ≫ exactSpecMap (firstVWholeRawFrameNormalizedMap K) =
      originalRawFrameClosureInclusion K true f := by
  have h : (originalVFirstWireProduct_closedProjection K f).comp (firstVWholeRawFrameNormalizedMap K) =
      ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) :=
    RingHom.ext (originalVFirstWireProduct_closedProjection_read K f)
  change exactSpecMap (originalVFirstWireProduct_closedProjection K f) ≫
    exactSpecMap (firstVWholeRawFrameNormalizedMap K) = exactSpecMap (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalVProduct_graph_closed (f : Fin 4 → Bool) : Topology.IsClosedEmbedding (originalVFrameToWireProduct K f).base :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective (OriginalRawFrameClosureRing K true f)
    (originalVFirstWireProduct_closedProjection K f) (originalVProductGraphProjection_surjective K f)

#print axioms originalVProductGraphProjection_surjective
#print axioms originalVProduct_graph_reads_raw
#print axioms originalVProduct_graph_closed

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstVWireProductGraphClosed
