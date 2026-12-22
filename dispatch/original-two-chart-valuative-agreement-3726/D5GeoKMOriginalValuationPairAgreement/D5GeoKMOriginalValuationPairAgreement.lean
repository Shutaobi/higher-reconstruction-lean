import D5GeoKMOriginalValuationPair

/-! Two integral dehomogenizations of the same ordered projective
field point agree in a common affine chart, and in opposite charts
their actual integral coordinates are units and inverse. This uses
the test-ring injection, not separatedness or a properness theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalValuationPair

universe u v
variable {R : Type u} {F : Type v} [CommRing R] [Field F]
variable (ι : R →+* F) (inj : Function.Injective ι)
variable {x y : F} {r s : R}

include inj

theorem pairChartRead_same (b : Bool) (h₁ : pairChartRead ι x y b r)
    (h₂ : pairChartRead ι x y b s) : r = s := by
  cases b with
  | false =>
      change x ≠ 0 ∧ ι r = y / x at h₁
      change x ≠ 0 ∧ ι s = y / x at h₂
      exact inj (h₁.2.trans h₂.2.symm)
  | true =>
      change y ≠ 0 ∧ ι r = x / y at h₁
      change y ≠ 0 ∧ ι s = x / y at h₂
      exact inj (h₁.2.trans h₂.2.symm)

private theorem pairChartRead_false_true_mul (h₁ : pairChartRead ι x y false r)
    (h₂ : pairChartRead ι x y true s) : r * s = 1 := by
  change x ≠ 0 ∧ ι r = y / x at h₁
  change y ≠ 0 ∧ ι s = x / y at h₂
  apply inj
  rw [map_mul, h₁.2, h₂.2, div_mul_div_comm, mul_comm y x,
    div_self (mul_ne_zero h₁.1 h₂.1), map_one]

theorem pairChartRead_switch (b b' : Bool) (he : b ≠ b')
    (h₁ : pairChartRead ι x y b r) (h₂ : pairChartRead ι x y b' s) : r * s = 1 := by
  cases b <;> cases b'
  · exact (he rfl).elim
  · exact pairChartRead_false_true_mul ι inj h₁ h₂
  · exact (mul_comm _ _).trans (pairChartRead_false_true_mul ι inj h₂ h₁)
  · exact (he rfl).elim

theorem pairChartRead_switch_isUnit (b b' : Bool) (he : b ≠ b')
    (h₁ : pairChartRead ι x y b r) (h₂ : pairChartRead ι x y b' s) : IsUnit r :=
  isUnit_of_mul_eq_one _ _ (pairChartRead_switch ι inj b b' he h₁ h₂)

#print axioms pairChartRead_same
#print axioms pairChartRead_switch
#print axioms pairChartRead_switch_isUnit
end HigherReconstruction.D5Contact.HROriginalValuationPair
