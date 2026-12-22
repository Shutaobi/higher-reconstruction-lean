import HigherReconstruction.HRMarkedCFOriginalS2RefilledInsideStep31

/-! Accumulate the true within-cluster additions to the original
outside operator phase. The surviving subsequence has exactly the
same signed dynamic Leibniz positions and degree updates. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1800000

def cfOriginalS2OutsideExtraPhase31
    (u : CFOriginalS2RefillSelection31 F L h) (c : CFOriginalS2OutsideAxis31 F L h → Option I)
    (d : Vertex b m → ℤ) : List (CFOriginalS2OutsideAxis31 F L h) → ℤ
  | [] => 0
  | i::l => axisDegree (c i)*cfOriginalS2OuterRefillPrefixAt31 F L h d u i +
      cfOriginalS2OutsideExtraPhase31 u c
        (cfActualArcBody31 (cfOriginalS2RefillOutsideArc31 F L h i (u i)) (c i) d) l

theorem cfOriginalS2OutsideExtraPhase_packed31
    (u : CFOriginalS2RefillSelection31 F L h) (c : CFOriginalS2OutsideAxis31 F L h → Option I)
    (d : Vertex b m → ℤ) (l : List (CFOriginalS2OutsideAxis31 F L h)) :
    cfOriginalS2OutsideExtraPhase31 F L h u c d l =
      cfActualRefillPackedPhase31 (cfOriginalS2InnerOnFin31 F L d) (cfOriginalS2OuterPackedWord31 F L h u c l) := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    let a := cfOriginalS2RefillOutsideArc31 F L h i (u i)
    rw [cfOriginalS2OutsideExtraPhase31,ih]
    by_cases ht : inside F.aerials F.grounds a.2
    · let j := (cfOriginalS2ClusterFin31 F L).symm ⟨a.2,ht⟩
      have e : a.2=((cfOriginalS2ClusterFin31 F L) j).val :=
        (congrArg Subtype.val ((cfOriginalS2ClusterFin31 F L).apply_symm_apply ⟨a.2,ht⟩)).symm
      have hPrefix : cfOriginalS2OuterRefillPrefixAt31 F L h d u i =
          cfActualFinPrefixDegree31 (cfOriginalS2InnerOnFin31 F L d) j := by
        rw [cfOriginalS2OuterRefillPrefixAt31,dif_pos ht,cfOriginalS2InnerOnFin_prefix31]
      have hWord : cfOriginalS2OuterPackedWord31 F L h u c (i::l) =
          (j,c i)::cfOriginalS2OuterPackedWord31 F L h u c l := by
        have hi : cfOriginalS2OuterMarkTargetIndex31 F L h u i = some j := by
          change (if H : inside F.aerials F.grounds a.2 then
            some ((cfOriginalS2ClusterFin31 F L).symm ⟨a.2,H⟩) else none) = some j
          exact dif_pos ht
        simp only [cfOriginalS2OuterPackedWord31,List.filterMap_cons,hi,Option.map_some]
      rw [hPrefix,hWord,cfActualRefillPackedPhase31,cfOriginalS2InnerOnFin_hit31 F L a (c i) d j e]
    · have hWord : cfOriginalS2OuterPackedWord31 F L h u c (i::l) =
          cfOriginalS2OuterPackedWord31 F L h u c l := by
        have hi : cfOriginalS2OuterMarkTargetIndex31 F L h u i = none := by
          change (if H : inside F.aerials F.grounds a.2 then
            some ((cfOriginalS2ClusterFin31 F L).symm ⟨a.2,H⟩) else none) = none
          exact dif_neg ht
        simp only [cfOriginalS2OuterPackedWord31,List.filterMap_cons,hi,Option.map_none]
      rw [cfOriginalS2OuterRefillPrefixAt31,dif_neg ht,mul_zero,zero_add,hWord,
        cfOriginalS2InnerOnFin_miss31 F L a (c i) d ht]

#print axioms cfOriginalS2OutsideExtraPhase_packed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
