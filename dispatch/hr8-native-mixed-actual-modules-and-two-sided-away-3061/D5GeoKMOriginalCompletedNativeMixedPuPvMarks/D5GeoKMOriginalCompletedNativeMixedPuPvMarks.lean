import D5GeoKMOriginalFirstUCompletedSidePu
import D5GeoKMW4NativeSpecialization
import D5GeoKMFrameProduct

/-! The actual completed sixth mark Pu meets the old native V mark
Pv on the very same first reciprocal overlap. This is a bridge to
the existing frame-product theorem, not a comparison made on the
whole sixth by inverting its first ratio. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance nativeMixedUChartAction :
    DistribMulAction (ActualUCompletedChart c i) (ActualUCompletedChart c i) :=
  (@Semiring.toModule (ActualUCompletedChart c i)
    (Ideal.Quotient.semiring (relations (actual c i).rev))).toDistribMulAction
local instance nativeMixedVChartAction :
    DistribMulAction (KMOverlap.VChart c i) (KMOverlap.VChart c i) :=
  (@Semiring.toModule (KMOverlap.VChart c i)
    (Ideal.Quotient.semiring (relations (actual c i)))).toDistribMulAction

def actualCompletedUNativeOverlapRead : ActualUCompletedChart c i →+* Overlap (actual c i).rev :=
  algebraMap _ _

def actualCompletedVNativeOverlapRead : KMOverlap.VChart c i →+* Overlap (actual c i) :=
  algebraMap _ _

theorem actualCompletedUPu_on_nativeOverlap :
    actualCompletedUNativeOverlapRead c i (actualUCompletedPu c i) =
      otherProductOnChart (actual c i).rev (frameArcCoeff c) := by
  unfold actualUCompletedPu otherProductOnChart
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [(actualCompletedUNativeOverlapRead c i).map_add, (actualCompletedUNativeOverlapRead c i).map_one,
    (actualCompletedUNativeOverlapRead c i).map_mul]
  rfl

theorem actualCompletedVPv_on_nativeOverlap :
    actualCompletedVNativeOverlapRead c i (headPv c i) = residualProduct (actual c i) (frameArcCoeff c) := by
  unfold headPv residualProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  unfold headFactor
  rw [(actualCompletedVNativeOverlapRead c i).map_add]
  rfl

theorem actualCompletedNativeOverlap_Pv_to_Pu :
    actualOverlap c i (actualCompletedVNativeOverlapRead c i (headPv c i)) =
      recipGen (actual c i).rev ^ 5 * actualCompletedUNativeOverlapRead c i (actualUCompletedPu c i) := by
  rw [actualCompletedVPv_on_nativeOverlap, actual_residual_product, map_mul, map_pow, actualOverlap_gen,
    actual_other_product_reciprocal, ← actualCompletedUPu_on_nativeOverlap]

theorem actualCompletedNativeOverlap_Pv_associated_Pu :
    Associated (actualCompletedUNativeOverlapRead c i (actualUCompletedPu c i))
      (actualOverlap c i (actualCompletedVNativeOverlapRead c i (headPv c i))) := by
  have hu : IsUnit (recipGen (actual c i).rev) := isUnit_of_mul_eq_one _ _ (recip_gen (actual c i).rev)
  obtain ⟨w, hw⟩ := hu.pow 5
  refine ⟨w, ?_⟩
  calc
    _ = actualCompletedUNativeOverlapRead c i (actualUCompletedPu c i) * recipGen (actual c i).rev ^ 5 :=
      congrArg (fun x => actualCompletedUNativeOverlapRead c i (actualUCompletedPu c i) * x) hw
    _ = recipGen (actual c i).rev ^ 5 * actualCompletedUNativeOverlapRead c i (actualUCompletedPu c i) :=
      mul_comm _ _
    _ = _ := (actualCompletedNativeOverlap_Pv_to_Pu c i).symm

#print axioms actualCompletedUPu_on_nativeOverlap
#print axioms actualCompletedVPv_on_nativeOverlap
#print axioms actualCompletedNativeOverlap_Pv_to_Pu
#print axioms actualCompletedNativeOverlap_Pv_associated_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
