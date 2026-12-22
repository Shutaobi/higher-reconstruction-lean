import HigherReconstruction.HRMarkedCFOriginalS2OuterTotalState31

/-! The exact source and target prefixes of each real reattached
outside arc. Only a genuinely marked arc sees any within-cluster
degrees, and those are precisely the earlier actual inside vertices. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1650000

def cfOriginalS2OuterRefillPrefixAt31 (d : Vertex b m → ℤ)
    (u : CFOriginalS2RefillSelection31 F L h) (i : CFOriginalS2OutsideAxis31 F L h) : ℤ :=
  let t := (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2
  if ht : inside F.aerials F.grounds t then
    let j := (cfOriginalS2ClusterFin31 F L).symm ⟨t,ht⟩
    (((cfOriginalS2ClusterVertexOrder31 F L).take j.val).map d).sum
  else 0

theorem cfOriginalS2RefilledTargetPrefix31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (zero : ∀ j∈F.aerials, s (j,none)=0)
    (u : CFOriginalS2RefillSelection31 F L h) (i : CFOriginalS2OutsideAxis31 F L h) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) (total s d)
      (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 =
        cfActualRankPrefix31 cfActualFactorRank31
          (cfActualFactorTotalDegree31 (cfOriginalS2OuterStock31 F L s) (cfOriginalS2OuterBlockDegree31 F L d))
          ((cfActualOutsideFactor31 F L h).factor.edge i).2 +
        cfOriginalS2OuterRefillPrefixAt31 F L h d u i := by
  let a := cfOriginalS2RefillOutsideArc31 F L h i (u i)
  let v := ((cfActualOutsideFactor31 F L h).factor.edge i).2
  let R := cfOriginalS2ExpandedAddress31 F L
  let E := cfOriginalS2OuterVertexEquiv31 F L
  let D := total s d
  let T := cfActualFactorTotalDegree31 (cfOriginalS2OuterStock31 F L s) (cfOriginalS2OuterBlockDegree31 F L d)
  have hT : cfOriginalS2OuterBlockDegree31 F L D = T := cfOriginalS2OuterTotal_read31 F L s d zero
  change cfActualRankPrefix31 R D a.2 = cfActualRankPrefix31 cfActualFactorRank31 T v + _
  by_cases hi : inside F.aerials F.grounds a.2
  · let j := (cfOriginalS2ClusterFin31 F L).symm ⟨a.2,hi⟩
    have hj : ((cfOriginalS2ClusterFin31 F L) j).val = a.2 :=
      congrArg Subtype.val ((cfOriginalS2ClusterFin31 F L).apply_symm_apply ⟨a.2,hi⟩)
    have ht : v = (.inr (cfOriginalS2MarkedGround31 F L) : CFOriginalS2OuterVertex31 F) :=
      (cfOriginalS2OuterRefillTarget_marked31 F L h u i).mp hi
    have hP := cfOriginalS2ExpandedOuterPrefix_inside31 F L D j
    rw [hj,hT] at hP
    have hh : (((cfOriginalS2ClusterVertexOrder31 F L).take j.val).map D).sum =
        (((cfOriginalS2ClusterVertexOrder31 F L).take j.val).map d).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      exact cfOriginalS2ZeroInside_total31 F s d zero x
        ((cfOriginalS2ClusterVertexOrder_mem31 F L x).mp (List.mem_of_mem_take hx))
    rw [hP,ht,hh,cfOriginalS2OuterRefillPrefixAt31,dif_pos hi]
  · let z : CFOriginalS2OutsideVertex31 F := ⟨a.2,hi⟩
    have ht : v=E.symm (some z) := (cfOriginalS2OuterRefillTarget_survivor31 F L h u i z).mp rfl
    have hP := cfOriginalS2ExpandedOuterPrefix_survivor31 F L D z
    rw [hT] at hP
    rw [hP,ht,cfOriginalS2OuterRefillPrefixAt31,dif_neg hi,add_zero]

def cfOriginalS2RefilledSourceVertex31 (i : CFOriginalS2OutsideAxis31 F L h) : CFOriginalS2OutsideVertex31 F :=
  let q := L.oa (((cfActualOutsideFactor31 F L h).factor.edge i).1)
  ⟨.inl q.val,q.property⟩

theorem cfOriginalS2RefilledSourceVertex_read31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) :
    (cfOriginalS2RefilledSourceVertex31 F L h i).val = .inl (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1 :=
  congrArg Sum.inl (cfOriginalS2OuterSource_refilled31 F L h u i).symm

theorem cfOriginalS2RefilledSourceVertex_outer31 (i : CFOriginalS2OutsideAxis31 F L h) :
    (cfOriginalS2OuterVertexEquiv31 F L).symm (some (cfOriginalS2RefilledSourceVertex31 F L h i)) =
      .inl (((cfActualOutsideFactor31 F L h).factor.edge i).1) := by
  apply (cfOriginalS2OuterVertexEquiv31 F L).injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem cfOriginalS2RefilledSourcePrefix31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (zero : ∀ j∈F.aerials, s (j,none)=0)
    (u : CFOriginalS2RefillSelection31 F L h) (i : CFOriginalS2OutsideAxis31 F L h) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) (total s d)
      (.inl (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1) =
        cfActualRankPrefix31 cfActualFactorRank31
          (cfActualFactorTotalDegree31 (cfOriginalS2OuterStock31 F L s) (cfOriginalS2OuterBlockDegree31 F L d))
          (.inl (((cfActualOutsideFactor31 F L h).factor.edge i).1)) := by
  have hP := cfOriginalS2ExpandedOuterPrefix_survivor31 F L (total s d) (cfOriginalS2RefilledSourceVertex31 F L h i)
  rw [cfOriginalS2RefilledSourceVertex_read31 F L h u i,cfOriginalS2RefilledSourceVertex_outer31,
    cfOriginalS2OuterTotal_read31 F L s d zero] at hP
  exact hP

#print axioms cfOriginalS2RefilledTargetPrefix31
#print axioms cfOriginalS2RefilledSourceVertex_read31
#print axioms cfOriginalS2RefilledSourceVertex_outer31
#print axioms cfOriginalS2RefilledSourcePrefix31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
