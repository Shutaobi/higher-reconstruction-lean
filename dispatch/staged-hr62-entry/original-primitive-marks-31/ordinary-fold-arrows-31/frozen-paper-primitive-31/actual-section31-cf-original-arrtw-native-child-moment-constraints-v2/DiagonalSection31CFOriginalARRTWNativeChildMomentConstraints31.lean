import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftStep31
import Mathlib.Tactic.Ring

/-! The true moment-one constraints coupling adjacent native chart
parameters, with exact original leaf multiplicities and the
positive scale square. This is the small algebraic constraint
read needed to compare the published parameter chart to the
mean/radius tuple. All labels are kept and no new chart is assumed. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31ARRTWNativeMoment_reinsertSum31 {J : Type*} [Fintype J]
    (z : CF31ARRTWEllipsoid J) (a : ℝ × ℝ) (r : ℝ) :
    let p (j : J) := a + r • z.val j
    (∑ j : J, (p j).1) = (Fintype.card J : ℝ) * a.1 ∧
    (∑ j : J, (p j).2) = (Fintype.card J : ℝ) * a.2 ∧
    (∑ j : J, ((p j).1^2+(p j).2^2)) = (Fintype.card J : ℝ) * (a.1^2+a.2^2)+r^2 := by
  let p (j : J) := a + r • z.val j
  change (∑ j : J, (p j).1) = _ ∧ (∑ j : J, (p j).2) = _ ∧ (∑ j : J, ((p j).1^2+(p j).2^2)) = _
  refine ⟨?_,?_,?_⟩
  · change (∑ j : J, (a.1+r*(z.val j).1)) = _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,z.property.1,mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · change (∑ j : J, (a.2+r*(z.val j).2)) = _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,z.property.2.1,mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · have h (j : J) : (p j).1^2+(p j).2^2 =
        (a.1^2+a.2^2) + ((2*a.1*r)*(z.val j).1 + (2*a.2*r)*(z.val j).2) +
          r^2*((z.val j).1^2+(z.val j).2^2) := by
      change (a.1+r*(z.val j).1)^2+(a.2+r*(z.val j).2)^2 = _
      ring
    calc
      _ = ∑ j : J, ((a.1^2+a.2^2) + ((2*a.1*r)*(z.val j).1 + (2*a.2*r)*(z.val j).2) +
          r^2*((z.val j).1^2+(z.val j).2^2)) := Finset.sum_congr rfl (fun j _ => h j)
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,z.property.1,z.property.2.1,z.property.2.2,
          mul_zero,add_zero,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [mul_add]

variable {b n : ℕ}

theorem cf31ARRTWNativeChildParent_moments31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (B S : CF31ARRTWRetainedSubset31 b n) (hSB : S.val ⊆ B.val) :
    let p (j : ↥S.val) := cf31ARRTWActualChildInParent31 B S hSB w j
    let a := (cf31ARRTWActualChildGraftStep31 w B S hSB).1
    let r := (cf31ARRTWActualChildGraftStep31 w B S hSB).2
    (∑ j : ↥S.val, (p j).1) = (S.val.card : ℝ) * a.1 ∧
    (∑ j : ↥S.val, (p j).2) = (S.val.card : ℝ) * a.2 ∧
    (∑ j : ↥S.val, ((p j).1^2+(p j).2^2)) = (S.val.card : ℝ) * (a.1^2+a.2^2)+r^2 := by
  intro p a r
  have e : p = fun j => a+r • (w S).val j :=
    funext (fun j => cf31ARRTWActualChildGraftStep_read31 w hw B S hSB j)
  rw [e]
  simpa only [Fintype.card_coe] using cf31ARRTWNativeMoment_reinsertSum31 (w S) a r

#print axioms cf31ARRTWNativeMoment_reinsertSum31
#print axioms cf31ARRTWNativeChildParent_moments31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
