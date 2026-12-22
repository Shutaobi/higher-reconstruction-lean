import HROriginalKMFirstWireProductNative
import HROriginalKMNativeQuotientClosed
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMOriginalUFirstWireProductClosureIdeal
import D5GeoKMOriginalVFirstWireProductClosureIdeal

/-! Actual closed affine graph pieces inside the two genuine
first-wire products. The whole before-wire map is their exact
factorization, so the native cartesian product constructed upstream
has the original kernel at the smaller target as well. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstWireProductGraphClosed

open W4Universal UniversalResidual HROriginalKMPrincipalRingScheme HROriginalKMNativeQuotientClosed
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance firstWireClosedBeforeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance firstWireClosedUProduct : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance firstWireClosedVProduct : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance firstWireClosedDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance firstWireClosedRawCut (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

def originalUFrameToWireProduct (f : Fin 4 → Bool) :
    originalRawFrameClosureSpec K false f ⟶ Spec (CommRingCat.of (OriginalWholeUNormalizedAmbient K)) :=
  exactSpecMap (originalUFirstWireProduct_closedProjection K f)

def originalVFrameToWireProduct (f : Fin 4 → Bool) :
    originalRawFrameClosureSpec K true f ⟶ Spec (CommRingCat.of (ResidualAmbient K)) :=
  exactSpecMap (originalVFirstWireProduct_closedProjection K f)

private theorem originalUProduct_proj_surj (f : Fin 4 → Bool) :
    Function.Surjective (originalUFirstWireProduct_closedProjection K f) :=
  (originalWholeURawNormalizedCutEquiv K f).symm.surjective.comp Ideal.Quotient.mk_surjective

private theorem originalVProduct_proj_surj (f : Fin 4 → Bool) :
    Function.Surjective (originalVFirstWireProduct_closedProjection K f) :=
  (originalWholeRawVNormalizedEquiv K f).symm.surjective.comp Ideal.Quotient.mk_surjective

theorem originalUProduct_graph_reads_raw (f : Fin 4 → Bool) :
    originalUFrameToWireProduct K f ≫ exactSpecMap (originalWholeUNormalizedMap K) =
      originalRawFrameClosureInclusion K false f := by
  have h : (originalUFirstWireProduct_closedProjection K f).comp (originalWholeUNormalizedMap K) =
      ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) :=
    RingHom.ext (originalUFirstWireProduct_closedProjection_read K f)
  change exactSpecMap (originalUFirstWireProduct_closedProjection K f) ≫
    exactSpecMap (originalWholeUNormalizedMap K) = exactSpecMap (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalVProduct_graph_reads_raw (f : Fin 4 → Bool) :
    originalVFrameToWireProduct K f ≫ exactSpecMap (firstVWholeRawFrameNormalizedMap K) =
      originalRawFrameClosureInclusion K true f := by
  have h : (originalVFirstWireProduct_closedProjection K f).comp (firstVWholeRawFrameNormalizedMap K) =
      ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) :=
    RingHom.ext (originalVFirstWireProduct_closedProjection_read K f)
  change exactSpecMap (originalVFirstWireProduct_closedProjection K f) ≫
    exactSpecMap (firstVWholeRawFrameNormalizedMap K) = exactSpecMap (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalUProduct_graph_closed (f : Fin 4 → Bool) : IsClosedEmbedding (originalUFrameToWireProduct K f).base :=
  nativeSpec_surjection_closed _ _ (CommRingCat.ofHom (originalUFirstWireProduct_closedProjection K f))
    (originalUProduct_proj_surj K f)

theorem originalVProduct_graph_closed (f : Fin 4 → Bool) : IsClosedEmbedding (originalVFrameToWireProduct K f).base :=
  nativeSpec_surjection_closed _ _ (CommRingCat.ofHom (originalVFirstWireProduct_closedProjection K f))
    (originalVProduct_proj_surj K f)

theorem originalUProduct_graph_stalk_surj (f : Fin 4 → Bool) (x : originalRawFrameClosureSpec K false f) :
    Function.Surjective ((originalUFrameToWireProduct K f).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (originalUFirstWireProduct_closedProjection K f))
    (originalUProduct_proj_surj K f) x

theorem originalVProduct_graph_stalk_surj (f : Fin 4 → Bool) (x : originalRawFrameClosureSpec K true f) :
    Function.Surjective ((originalVFrameToWireProduct K f).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (originalVFirstWireProduct_closedProjection K f))
    (originalVProduct_proj_surj K f) x

#print axioms originalUProduct_graph_reads_raw
#print axioms originalVProduct_graph_reads_raw
#print axioms originalUProduct_graph_closed
#print axioms originalVProduct_graph_closed
#print axioms originalUProduct_graph_stalk_surj
#print axioms originalVProduct_graph_stalk_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstWireProductGraphClosed
