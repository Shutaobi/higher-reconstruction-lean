import D5ActualKMChainAdjacentWallConormal
import Mathlib.Tactic.Ring

/-! The two literal local conormal generators have the same ideal in
the original adjacent wall overlap, with inverse change q_R↦p_R²q_R.
The first-order coordinate read is valid in the actual common square
quotient. No Cartier or rank-one assertion is made before deriving
the source chart ideals and regularity. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual HROriginalKMOriginalAdjacentVPair
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

def actualKMAdjacentWallLeftNormal : ActualKMChainAdjacentWallOverlap K j :=
  actualKMChainAdjacentWallOverlapRead K j (originalAdjacentVPairLeft K j (pAt K j.castSucc))

def actualKMAdjacentWallRightNormal : ActualKMChainAdjacentWallOverlap K j :=
  actualKMChainAdjacentWallOverlapRead K j (originalAdjacentVPairRight K j (qAt K j.succ))

def actualKMAdjacentWallLeftCoordinate : ActualKMChainAdjacentWallOverlap K j :=
  actualKMChainAdjacentWallOverlapRead K j (originalAdjacentVPairLeft K j (qAt K j.castSucc))

def actualKMAdjacentWallRightCoordinate : ActualKMChainAdjacentWallOverlap K j :=
  actualKMChainAdjacentWallOverlapRead K j (originalAdjacentVPairRight K j (pAt K j.succ))

theorem actualKMAdjacentWallCoordinates_reciprocal :
    actualKMAdjacentWallLeftCoordinate K j * actualKMAdjacentWallRightCoordinate K j = 1 := by
  let f := actualKMChainAdjacentWallOverlapRead K j
  exact (map_mul f _ _).symm.trans
    ((congrArg (fun a : OriginalAdjacentVPair K j => f a) (originalAdjacentVPair_inversePQ K j)).trans (map_one f))

theorem actualKMAdjacentWallNormals_inverse :
    (actualKMAdjacentWallRightCoordinate K j)^2 * actualKMAdjacentWallRightNormal K j =
      actualKMAdjacentWallLeftNormal K j := by
  let u := actualKMAdjacentWallLeftCoordinate K j
  let v := actualKMAdjacentWallRightCoordinate K j
  let l := actualKMAdjacentWallLeftNormal K j
  let r := actualKMAdjacentWallRightNormal K j
  have hq : r = u ^ 2 * l := actualKMChainAdjacentWallConormal_transition K j
  have hu : v ^ 2 * u ^ 2 = 1 := by
    calc
      _ = (u*v)^2 := by ring
      _ = 1 := by rw [show u*v=1 from actualKMAdjacentWallCoordinates_reciprocal K j, one_pow]
  calc
    _ = v^2 * (u^2 * l) := congrArg (fun a : ActualKMChainAdjacentWallOverlap K j => v^2 * a) hq
    _ = l := by rw [← mul_assoc, hu, one_mul]

abbrev ActualKMAdjacentWallLeftNormalIdeal :=
  Ideal.span ({actualKMAdjacentWallLeftNormal K j} : Set (ActualKMChainAdjacentWallOverlap K j))
abbrev ActualKMAdjacentWallRightNormalIdeal :=
  Ideal.span ({actualKMAdjacentWallRightNormal K j} : Set (ActualKMChainAdjacentWallOverlap K j))

theorem actualKMAdjacentWallNormals_ideals :
    ActualKMAdjacentWallLeftNormalIdeal K j = ActualKMAdjacentWallRightNormalIdeal K j := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    rw [Set.mem_singleton_iff.mp ha, ← actualKMAdjacentWallNormals_inverse K j]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    intro a ha
    have hr : actualKMAdjacentWallRightNormal K j =
        (actualKMAdjacentWallLeftCoordinate K j)^2 * actualKMAdjacentWallLeftNormal K j :=
      actualKMChainAdjacentWallConormal_transition K j
    rw [Set.mem_singleton_iff.mp ha, hr]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

def actualKMAdjacentWallNormalFirstOrderRead :
    ActualKMChainAdjacentWallOverlap K j →+*
      (ActualKMChainAdjacentWallOverlap K j ⧸ (ActualKMAdjacentWallLeftNormalIdeal K j)^2) :=
  Ideal.Quotient.mk _

theorem actualKMAdjacentWallNormals_first_order :
    actualKMAdjacentWallNormalFirstOrderRead K j (actualKMAdjacentWallRightNormal K j) =
      (actualKMAdjacentWallNormalFirstOrderRead K j (actualKMAdjacentWallLeftCoordinate K j))^2 *
        actualKMAdjacentWallNormalFirstOrderRead K j (actualKMAdjacentWallLeftNormal K j) := by
  have h : actualKMAdjacentWallRightNormal K j =
      (actualKMAdjacentWallLeftCoordinate K j)^2 * actualKMAdjacentWallLeftNormal K j :=
    actualKMChainAdjacentWallConormal_transition K j
  have hm := congrArg (fun a => actualKMAdjacentWallNormalFirstOrderRead K j a) h
  simpa only [map_mul, map_pow] using hm

#print axioms actualKMAdjacentWallCoordinates_reciprocal
#print axioms actualKMAdjacentWallNormals_inverse
#print axioms actualKMAdjacentWallNormals_ideals
#print axioms actualKMAdjacentWallNormals_first_order
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
