import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenDoubleReadConfig31

/-! In the original retained-factor product, the factor for the entire
doubled label set is exactly the original centered moment-one section.
It faithfully detects the original open positive-affine orbit, not an
orbit with additional rotation or label permutations. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWWholeRetained31 (b n : ℕ) : CF31ARRTWRetainedSubset31 b n := by
  refine ⟨Finset.univ,Finset.one_lt_card.mpr ?_⟩
  refine ⟨.inl 0,Finset.mem_univ _,.inr (.inl 0),Finset.mem_univ _,?_⟩
  intro h
  cases h

theorem cf31ARRTWOpenEllipsoid_wholeRead31 (U : CFConfPlus31 ℝ b n)
    (i : CFDoubleLabels31 b n) :
    (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWWholeRetained31 b n)).val
        ⟨i,Finset.mem_univ _⟩ = cf31DoubleOpenPoint (cf31ARRTWOpenCentred U) i := by
  let S := cf31ARRTWWholeRetained31 b n
  let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
  have m : (∑ p, (z p).1) = 0 ∧ (∑ p, (z p).2) = 0 ∧
      (∑ p, ((z p).1^2 + (z p).2^2)) = 1 := cf31ARRTWOpenCentred_moments31 U
  have hc : cf31ARRTWClusterCenter31 S.val z = 0 := by
    change ((∑ j, (z j).1) / ((Finset.univ : Finset (CFDoubleLabels31 b n)).card : ℝ),
      (∑ j, (z j).2) / ((Finset.univ : Finset (CFDoubleLabels31 b n)).card : ℝ)) =
      (0 : ℝ × ℝ)
    rw [m.1,m.2.1,zero_div,zero_div]
    rfl
  have hr : cf31ARRTWClusterRadius31 S.val z = 1 := by
    unfold cf31ARRTWClusterRadius31 cf31ARRTWClusterMoment31
    rw [hc]
    change Real.sqrt (∑ p, ((z p - 0).1^2 + (z p - 0).2^2)) = 1
    simp only [sub_zero,m.2.2,Real.sqrt_one]
  rw [cf31ARRTWOpenEllipsoid_at31]
  change (cf31ARRTWClusterRadius31 S.val z)⁻¹ • (z i - cf31ARRTWClusterCenter31 S.val z) = z i
  rw [hr,hc,inv_one,sub_zero,one_smul]

theorem cf31ARRTWWholeFactor_normalized_injective31 (U V : CFConfPlus31 ℝ b n)
    (e : cf31ARRTWOpenEllipsoid31 U (cf31ARRTWWholeRetained31 b n) =
      cf31ARRTWOpenEllipsoid31 V (cf31ARRTWWholeRetained31 b n)) :
    cfNormalizeAffine31 U = cfNormalizeAffine31 V := by
  have h : cf31DoubleOpenPoint (cf31ARRTWOpenCentred U) =
      cf31DoubleOpenPoint (cf31ARRTWOpenCentred V) := by
    funext i
    have hi := congrArg
      (fun v : CF31ARRTWEllipsoid (↥(cf31ARRTWWholeRetained31 b n).val) =>
        v.val ⟨i,Finset.mem_univ _⟩) e
    exact (cf31ARRTWOpenEllipsoid_wholeRead31 U i).symm.trans
      (hi.trans (cf31ARRTWOpenEllipsoid_wholeRead31 V i))
  have hz : cf31ARRTWOpenCentred U = cf31ARRTWOpenCentred V := by
    apply CFConfPlus31.ext
    · funext i
      exact congrFun h (.inl i)
    · funext j
      exact congrArg (fun p : ℝ × ℝ => p.1) (congrFun h (.inr (.inr j)))
  exact (cf31ARRTWOpenCentred_normalize31 U).symm.trans
    ((congrArg cfNormalizeAffine31 hz).trans (cf31ARRTWOpenCentred_normalize31 V))

#print axioms cf31ARRTWOpenEllipsoid_wholeRead31
#print axioms cf31ARRTWWholeFactor_normalized_injective31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
