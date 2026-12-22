import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftStep31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidLeafSeparation31

/-! A retained grandchild may be read in its grandparent directly or
through the same retained intermediate factor. This is exact
composition of the native ARRTW affine graft steps on the actual
closure, including when either relative radius vanishes. The
nonzero gap used to identify the two scalars belongs to the
grandchild's own moment-one factor, not to a possibly collapsed
image in its parent. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWActualChildGraftStep_comp31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (A B C : CF31ARRTWRetainedSubset31 b n) (hBA : B.val ⊆ A.val) (hCB : C.val ⊆ B.val) :
    let p := cf31ARRTWActualChildGraftStep31 w A B hBA
    let q := cf31ARRTWActualChildGraftStep31 w B C hCB
    let t := cf31ARRTWActualChildGraftStep31 w A C (hCB.trans hBA)
    t = (p.1 + p.2 • q.1, p.2 * q.2) := by
  intro p q t
  have gap (i j : ↥C.val) : t.2 • ((w C).val i - (w C).val j) =
      (p.2*q.2) • ((w C).val i - (w C).val j) := by
    let ii : ↥B.val := ⟨i.val,hCB i.property⟩
    let jj : ↥B.val := ⟨j.val,hCB j.property⟩
    have e : (w B).val ii - (w B).val jj = q.2 • ((w C).val i - (w C).val j) :=
      cf31ARRTWActualChildGap_onClosure31 B C hCB i j w hw
    calc
      _ = cf31ARRTWActualChildInParent31 A C (hCB.trans hBA) w i -
          cf31ARRTWActualChildInParent31 A C (hCB.trans hBA) w j :=
        (cf31ARRTWActualChildGap_onClosure31 A C (hCB.trans hBA) i j w hw).symm
      _ = p.2 • ((w B).val ii - (w B).val jj) :=
        cf31ARRTWActualChildGap_onClosure31 A B hBA ii jj w hw
      _ = _ := by rw [e,smul_smul]
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one C.property)
  let i : ↥C.val := ⟨k,hk⟩
  obtain ⟨j,hj⟩ := cf31ARRTWEllipsoid_leafSeparation31 (w C) i
  let d : ℝ × ℝ := (w C).val j - (w C).val i
  have hd : d ≠ 0 := sub_ne_zero.mpr hj
  have he : t.2 • d = (p.2*q.2) • d := gap j i
  have hr : t.2 = p.2*q.2 := by
    by_cases h₁ : d.1 = 0
    · have h₂ : d.2 ≠ 0 := fun h₂ => hd (Prod.ext h₁ h₂)
      have hh : t.2*d.2 = (p.2*q.2)*d.2 := congrArg Prod.snd he
      exact mul_right_cancel₀ h₂ hh
    · have hh : t.2*d.1 = (p.2*q.2)*d.1 := congrArg Prod.fst he
      exact mul_right_cancel₀ h₁ hh
  let ii : ↥B.val := ⟨i.val,hCB i.property⟩
  have read₁ : cf31ARRTWActualChildInParent31 A C (hCB.trans hBA) w i =
      p.1 + p.2 • (w B).val ii := cf31ARRTWActualChildGraftStep_read31 w hw A B hBA ii
  have read₂ : (w B).val ii = q.1 + q.2 • (w C).val i :=
    cf31ARRTWActualChildGraftStep_read31 w hw B C hCB i
  have read₃ : cf31ARRTWActualChildInParent31 A C (hCB.trans hBA) w i =
      t.1 + t.2 • (w C).val i :=
    cf31ARRTWActualChildGraftStep_read31 w hw A C (hCB.trans hBA) i
  have hc : t.1 + t.2 • (w C).val i = (p.1+p.2 • q.1) + (p.2*q.2) • (w C).val i := by
    rw [← read₃,read₁,read₂,smul_add,smul_smul,add_assoc]
  rw [hr] at hc
  exact Prod.ext (add_right_cancel hc) hr

#print axioms cf31ARRTWActualChildGraftStep_comp31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
