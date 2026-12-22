import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionChild31

/-! The exact zero locus of an actual retained relative radius:
it vanishes precisely when every child leaf is in one actual
equality fibre of the parent. This uses the parent-centered
moment-zero condition directly, and the canonical child-gap
identity in the other direction. Both implications use the
same original labels, including at multiple collisions. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31ARRTWConstantClusterRadius_zero31 {J : Type*} [Fintype J] [Nonempty J]
    (c : ℝ × ℝ) :
    cf31ARRTWClusterRadius31 (Finset.univ : Finset J) (fun _ => c) = 0 := by
  have hn : (Fintype.card J : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card J)).ne'
  have hc : cf31ARRTWClusterCenter31 (Finset.univ : Finset J) (fun _ => c) = c := by
    apply Prod.ext
    · change (∑ _j : J, c.1) / ((Finset.univ : Finset J).card : ℝ) = c.1
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact (congrArg (fun k : ℝ => k / (Fintype.card J : ℝ)) (mul_comm _ _)).trans
        (mul_div_cancel_right₀ _ hn)
    · change (∑ _j : J, c.2) / ((Finset.univ : Finset J).card : ℝ) = c.2
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact (congrArg (fun k : ℝ => k / (Fintype.card J : ℝ)) (mul_comm _ _)).trans
        (mul_div_cancel_right₀ _ hn)
  unfold cf31ARRTWClusterRadius31 cf31ARRTWClusterMoment31
  rw [hc]
  simp only [sub_self,Prod.fst_zero,Prod.snd_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
    Finset.sum_const_zero,Real.sqrt_zero]

theorem cf31ARRTWActualChildScale_zero_iff31
    (B S : CF31ARRTWRetainedSubset31 b n) (hSB : S.val ⊆ B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i : ↥S.val) :
    cf31ARRTWActualChildScale31 B S hSB w = 0 ↔
      S.val ⊆ cf31ARRTWCollisionChild31 w B ⟨i.val,hSB i.property⟩ := by
  let p := cf31ARRTWActualChildInParent31 B S hSB w
  let I : ↥B.val := ⟨i.val,hSB i.property⟩
  constructor
  · intro h j hj
    let J : ↥S.val := ⟨j,hj⟩
    have e := cf31ARRTWActualChildGap_onClosure31 B S hSB J i w hw
    rw [h,zero_smul] at e
    exact (cf31ARRTWCollisionChild_mem31 w B I ⟨j,hSB hj⟩).mpr (sub_eq_zero.mp e)
  · intro h
    letI : Nonempty (↥S.val) := ⟨i⟩
    have e : p = fun _ => p i := by
      funext j
      exact (cf31ARRTWCollisionChild_mem31 w B I ⟨j.val,hSB j.property⟩).mp (h j.property)
    change cf31ARRTWClusterRadius31 Finset.univ p = 0
    exact (congrArg (cf31ARRTWClusterRadius31 (Finset.univ : Finset (↥S.val))) e).trans
      (cf31ARRTWConstantClusterRadius_zero31 (p i))

#print axioms cf31ARRTWActualChildScale_zero_iff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
