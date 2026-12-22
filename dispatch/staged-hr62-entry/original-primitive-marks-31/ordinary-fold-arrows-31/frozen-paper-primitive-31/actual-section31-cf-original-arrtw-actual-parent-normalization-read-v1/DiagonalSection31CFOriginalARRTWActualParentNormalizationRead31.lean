import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualCanonicalParentReserve31

/-! The weighted normalization uses exactly the true canonical
maximal child coordinates and physical radii. On positive reserve
the centers lie on the same weighted unit sphere after rescaling,
and multiplying back by the same positive reserve root reads
the original parent centers without choosing an alternate gauge. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWActualParentNormalization_read31
    (w₀ w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) :
    let C := cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P.val
    let m (S : ↥C) := S.val.card
    let h (S : ↥C) := (cf31ARRTWOriginalChildren_proper31 _ _ _ S.property).2.1
    let a (S : ↥C) := cf31ARRTWChildCenterIn31 P S.val (h S) w
    let r (S : ↥C) := cf31ARRTWActualChildRadiusAll31 w P S.val (h S)
    let q := cf31ARRTWRenormalizedChildCenters31 a r
    0 < cf31ARRTWParentRadiusReserve31 r →
      (∑ S : ↥C, (m S : ℝ) * (q S).1) = 0 ∧
      (∑ S : ↥C, (m S : ℝ) * (q S).2) = 0 ∧
      (∑ S : ↥C, (m S : ℝ) * ((q S).1^2+(q S).2^2)) = 1 ∧
      ∀ S, Real.sqrt (cf31ARRTWParentRadiusReserve31 r) • q S = a S := by
  intro C m h a r q hR
  obtain ⟨h₁,h₂,h₃⟩ := cf31ARRTWActualCanonicalParent_moments31 w₀ w hw P
  have hM : (∑ S : ↥C, (m S : ℝ) * ((a S).1^2+(a S).2^2)) = cf31ARRTWParentRadiusReserve31 r := by
    unfold cf31ARRTWParentRadiusReserve31
    have hsum : (∑ S : ↥C, ((m S : ℝ) * ((a S).1^2+(a S).2^2)+(r S)^2)) = 1 := h₃
    rw [Finset.sum_add_distrib] at hsum
    exact eq_sub_of_add_eq hsum
  exact cf31ARRTWParentCenters_renormalize31 m a r hR h₁ h₂ hM

theorem cf31ARRTWActualParentNormalization_atCenter31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀) :
    let C := cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P.val
    let h (S : ↥C) := (cf31ARRTWOriginalChildren_proper31 _ _ _ S.property).2.1
    let a (S : ↥C) := cf31ARRTWChildCenterIn31 P S.val (h S) w₀
    let r (S : ↥C) := cf31ARRTWActualChildRadiusAll31 w₀ P S.val (h S)
    cf31ARRTWRenormalizedChildCenters31 a r = a := by
  intro C h a r
  have e : cf31ARRTWParentRadiusReserve31 r = 1 :=
    (cf31ARRTWActualCanonicalParentReserve_centerPos31 w₀ hw P hP).2.1
  funext S
  simp only [cf31ARRTWRenormalizedChildCenters31,e,Real.sqrt_one,inv_one,one_smul]

#print axioms cf31ARRTWActualParentNormalization_read31
#print axioms cf31ARRTWActualParentNormalization_atCenter31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
