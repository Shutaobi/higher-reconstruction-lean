import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31

/-! Arbitrary child-factor normalization in the same actual retained
parent, with all leaf multiplicities and labels. This verifies the
open identity used in the ARRTW collision-tree description for a child
subset of any size, not just its ordered two-point directions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWActualChildInParent31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (w : CF31ARRTWEllipsoidProduct31 b n) (j : ↥S.val) :
    ℝ × ℝ := (w B).val ⟨j.val,hSB j.property⟩

private theorem cf31ARRTWActualScaleToSubtype31
    (S : CF31ARRTWRetainedSubset31 b n) (z : CFDoubleLabels31 b n → ℝ × ℝ)
    (j : ↥S.val) :
    cf31ARRTWClusterShape31 Finset.univ (fun i : ↥S.val => z i.val) j =
      cf31ARRTWClusterShape31 S.val z j.val := by
  let σ : ↥S.val ↪ CFDoubleLabels31 b n := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (Finset.univ : Finset (↥S.val)).map σ = S.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hi
      change k.val = i at hk
      exact hk ▸ k.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  exact (cf31ARRTWClusterShape_map31 Finset.univ σ z j).symm.trans
    (congrArg (fun C => cf31ARRTWClusterShape31 C z j.val) eq)

theorem cf31ARRTWActualChildInParent_openRead31 (U : CFConfPlus31 ℝ b n)
    (B S : CF31ARRTWRetainedSubset31 b n) (hSB : S.val ⊆ B.val) (j : ↥S.val) :
    cf31ARRTWClusterShape31 Finset.univ
        (cf31ARRTWActualChildInParent31 B S hSB (cf31ARRTWOpenEllipsoid31 U)) j =
      (cf31ARRTWOpenEllipsoid31 U S).val j := by
  let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
  have hB : 0 < cf31ARRTWClusterRadius31 B.val z :=
    cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective _)
  have eq : cf31ARRTWActualChildInParent31 B S hSB (cf31ARRTWOpenEllipsoid31 U) =
      fun i : ↥S.val => cf31ARRTWClusterShape31 B.val z i.val :=
    funext (fun i => cf31ARRTWOpenEllipsoid_at31 U B ⟨i.val,hSB i.property⟩)
  have hs := cf31ARRTWOriginalNestedOverlap31 U B.val S.val hSB ⟨j.val,j.property⟩ hB
  exact (congrArg (fun t => cf31ARRTWClusterShape31 Finset.univ t j) eq).trans
    ((hs.2 j).trans ((cf31ARRTWActualScaleToSubtype31 S z j).trans
      (cf31ARRTWOpenEllipsoid_at31 U S j).symm))

#print axioms cf31ARRTWActualChildInParent_openRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
