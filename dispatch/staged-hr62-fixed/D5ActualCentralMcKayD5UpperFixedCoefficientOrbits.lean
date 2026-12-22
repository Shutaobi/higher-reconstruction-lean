import D5ActualCentralMcKayD5UpperSixExponentNormalForm

/-! Exact coefficients of a series fixed by the literal rotation and
reflection. The result distinguishes an even diagonal from each
oriented non-diagonal pair. It is not an assertion about the range
of the central map or a sum over infinitely many orbits. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

theorem originalD5UpperRotation_coeff_zero_of_unsupported (z : K) (hord : orderOf z = 6)
    (f : D5McKayUpperRing K) (hf : originalD5UpperRotation K z z⁻¹ f = f)
    (e : Bool →₀ ℕ) (h : ¬Nat.ModEq 6 (e false) (e true)) :
    MvPowerSeries.coeff (R := K) e f = 0 := by
  by_contra hne
  exact h (originalD5UpperRotation_nonzeroCoeff_modEq K z hord f hf e hne)

theorem originalD5UpperReflection_diag_odd_coeff_zero [CharZero K]
    (f : D5McKayUpperRing K) (hf : originalD5UpperReflection K f = f)
    (n : ℕ) (hn : Odd n) :
    MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n 0) f = 0 := by
  let a : K := MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n 0) f
  have he : originalD5UpperSixRightExponent n 0 = originalD5UpperSixLeftExponent n 0 := by
    simp [originalD5UpperSixRightExponent, originalD5UpperSixLeftExponent]
  have h : a = -a := by
    simpa only [he, hn.neg_one_pow, neg_one_mul] using
      (originalD5UpperReflection_fixed_sixPair K f hf n 0)
  have h2 : (2 : K) * a = 0 := (two_mul a).trans
    ((congrArg (fun b : K => b + a) h).trans (neg_add_cancel a))
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem originalD5UpperFixed_nonzeroCoeff_orbit [CharZero K] (z : K) (hord : orderOf z = 6)
    (f : D5McKayUpperRing K) (hr : originalD5UpperRotation K z z⁻¹ f = f)
    (hs : originalD5UpperReflection K f = f) (e : Bool →₀ ℕ)
    (hne : MvPowerSeries.coeff (R := K) e f ≠ 0) :
    (e false = e true ∧ Even (e true) ∧ e = originalD5UpperSixLeftExponent (e true) 0) ∨
    (e true < e false ∧ ∃! k : ℕ, 0 < k ∧ e = originalD5UpperSixLeftExponent (e true) k) ∨
    (e false < e true ∧ ∃! k : ℕ, 0 < k ∧ e = originalD5UpperSixRightExponent (e false) k) := by
  rcases originalD5UpperSixExponent_normalForm e
    (originalD5UpperRotation_nonzeroCoeff_modEq K z hord f hr e hne) with hD | hL | hR
  · rcases hD with ⟨h, he⟩
    rcases Nat.even_or_odd (e true) with hv | hv
    · exact Or.inl ⟨h, hv, he⟩
    · exact False.elim (hne ((congrArg
        (fun q : Bool →₀ ℕ => MvPowerSeries.coeff (R := K) q f) he).trans
          (originalD5UpperReflection_diag_odd_coeff_zero K f hs (e true) hv)))
  · exact Or.inr (Or.inl hL)
  · exact Or.inr (Or.inr hR)

theorem originalD5UpperReflection_pairCoefficient_right
    (f : D5McKayUpperRing K) (hs : originalD5UpperReflection K f = f) (n k : ℕ) :
    MvPowerSeries.coeff (R := K) (originalD5UpperSixRightExponent n k) f =
      MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n k) f * (-1 : K) ^ n := by
  let a : K := MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n k) f
  let b : K := MvPowerSeries.coeff (R := K) (originalD5UpperSixRightExponent n k) f
  have h : a = (-1 : K) ^ n * b := originalD5UpperReflection_fixed_sixPair K f hs n k
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  change b = a * (-1 : K) ^ n
  calc
    b = ((-1 : K) ^ n * (-1 : K) ^ n) * b := by rw [hsign, one_mul]
    _ = (-1 : K) ^ n * a := by rw [mul_assoc, ← h]
    _ = _ := mul_comm _ _

#print axioms originalD5UpperRotation_coeff_zero_of_unsupported
#print axioms originalD5UpperReflection_diag_odd_coeff_zero
#print axioms originalD5UpperFixed_nonzeroCoeff_orbit
#print axioms originalD5UpperReflection_pairCoefficient_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
