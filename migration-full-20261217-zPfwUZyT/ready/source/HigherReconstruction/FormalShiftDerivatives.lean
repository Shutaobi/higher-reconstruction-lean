import HigherReconstruction.FormalDiagonalSubstitution

/-!
# Divided differences and their residual Hessian after z = y + a

Coordinate derivatives commute with the actual substitution F(y+a).
We check the chain rule on polynomials and extend by coefficientwise
continuity, using the polynomial density of the formal-series ring.
No continuity condition on Hochschild cochains is imposed.
-/

namespace HigherReconstruction.FormalShiftDerivatives

open FormalSeriesPartial FormalDividedDifference FormalDiagonalSubstitution MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

noncomputable section

variable {R I : Type*} [CommRing R] [DecidableEq I]

theorem coord_X (i j : I) :
    coordDeriv (R := R) i (X j) = if i = j then 1 else 0 := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_partial, coeff_X]
  by_cases h : i = j
  · subst j
    have hh : m + bump i = bump i ↔ m = 0 := by
      constructor
      · intro he
        apply add_right_cancel (b := bump i)
        simpa only [zero_add] using he
      · rintro rfl
        exact zero_add _
    change ((m i + 1 : ℕ) : R) * (if m + bump i = bump i then 1 else 0) =
      coeff (R := R) m ((if i = i then 1 else 0) : MvPowerSeries I R)
    by_cases hm : m = 0
    · subst m
      simp
    · simp [hh, hm, coeff_one]
  · rw [if_neg h, map_zero]
    have hh : m + bump i ≠ Finsupp.single j 1 := by
      intro he
      have g := DFunLike.congr_fun he i
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne h] at g
    rw [if_neg hh, mul_zero]

theorem continuous_coord [TopologicalSpace R] [ContinuousMul R] (i : I) :
    Continuous (coordDeriv (R := R) i : MvPowerSeries I R → MvPowerSeries I R) := by
  apply continuous_pi
  intro m
  change Continuous (fun f => coeff m (coordDeriv (R := R) i f))
  simp_rw [coeff_partial]
  exact continuous_const.mul (WithPiTopology.continuous_coeff R _)

variable [Fintype I]

def forwardHom : MvPowerSeries I R →ₐ[R] PairSeries R I :=
  substAlgHom shift_ok

theorem forward_X (i j : I) :
    coordDeriv (R := R) (Sum.inl i) (forwardHom (R := R) (X j)) =
      forwardHom (coordDeriv (R := R) i (X j)) := by
  have hz : forwardHom (R := R) (X j) = shift j := by
    rw [forwardHom, substAlgHom_apply, subst_X shift_ok]
  rw [hz]
  simp only [shift, y, z, map_add, coord_X, Sum.inl.injEq,
    Sum.inl_ne_inr, if_false, add_zero]
  split_ifs <;> simp

theorem polynomial_rule (i : I) (p : MvPolynomial I R) :
    coordDeriv (R := R) (Sum.inl i) (forwardHom (R := R) p) =
      forwardHom (coordDeriv (R := R) i p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C, c_eq_algebraMap, AlgHom.commutes,
      Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j ih =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
      Derivation.leibniz, smul_eq_mul, map_add, ih, forward_X]

/-- Check actual substitution, not a formal chain-rule hypothesis. -/
theorem shift_rule (i : I) (F : MvPowerSeries I R) :
    coordDeriv (R := R) (Sum.inl i) (subst (shift (R := R)) F) =
      subst (shift (R := R)) (coordDeriv (R := R) i F) := by
  letI : UniformSpace R := ⊥
  let f : MvPowerSeries I R → PairSeries R I := subst shift
  have hf : Continuous f := continuous_subst shift_ok
  have hg := (continuous_coord (R := R) (Sum.inl i : I ⊕ I)).comp hf
  have hh := hf.comp (continuous_coord (R := R) i)
  have he := (WithPiTopology.denseRange_toMvPowerSeries (R := R) (σ := I)).equalizer
    hg hh (funext fun p ↦ by
      simpa only [Function.comp_apply, f, forwardHom, substAlgHom_apply]
        using polynomial_rule (R := R) i p)
  exact congrFun he F

variable {k : Type*} [Field k] [CharZero k] [Algebra k R]

omit [CharZero k] in
/-- The first coefficient is the actual partial derivative of F on z=y. -/
theorem average_shift_diag (i : I) (F : MvPowerSeries I R) :
    cut (average (k := k) i (subst (shift (R := R)) F)) = subst (y (R := R)) (coordDeriv (R := R) i F) := by
  rw [average_diagonal, shift_rule, cut_shift]

/-- The hᵢⱼ coefficients yielded by the same averaging technique are
half the Hessian on z=y, with the choice h₀ⱼ=hᵢ₀=0 separate. -/
theorem average_shift_hessian (i j : I) (F : MvPowerSeries I R) :
    cut (average (k := k) j (average (k := k) i (subst (shift (R := R)) F))) =
      ((2 : k)⁻¹) • subst (y (R := R)) (coordDeriv (R := R) j (coordDeriv (R := R) i F)) := by
  rw [average_twice_diagonal, shift_rule, shift_rule, cut_shift]

def diagonal : I ⊕ I → MvPowerSeries I R
  | .inl i => X i
  | .inr i => X i

omit [DecidableEq I] in
theorem diagonal_ok : HasSubst (diagonal (R := R) (I := I)) :=
  hasSubst_of_constantCoeff_zero (fun i ↦ by cases i <;> exact constantCoeff_X _)

omit [DecidableEq I] in
/-- Evaluation z=y after a=z−y is exactly cut followed by evaluation. -/
theorem diagonal_back (G : PairSeries R I) :
    subst (diagonal (R := R)) (subst (back (R := R)) G) = subst (diagonal (R := R)) (cut G) := by
  rw [cut_is_subst, subst_comp_subst_apply back_ok diagonal_ok,
    subst_comp_subst_apply (HasSubst.smul_X _) diagonal_ok]
  congr 1
  funext i
  cases i with
  | inl j =>
    have hd := diagonal_ok (R := R) (I := I)
    have hz : ((mask (R := R) (I := I) • (X : I ⊕ I → PairSeries R I)) (Sum.inl j)) = 0 := by
      change (0 : R) • (z (R := R) j) = 0
      exact zero_smul _ _
    rw [hz]
    simp only [back, z, y]
    simp only [← substAlgHom_apply hd, map_sub, map_zero]
    simp only [substAlgHom_apply, subst_X hd, diagonal, sub_self]
  | inr j => simp [back, y, mask, diagonal, subst_X diagonal_ok]

omit [DecidableEq I] in
theorem diagonal_y (F : MvPowerSeries I R) :
    subst (diagonal (R := R)) (subst (y (R := R)) F) = F := by
  rw [subst_comp_subst_apply y_ok diagonal_ok]
  have h : (fun i ↦ subst (diagonal (R := R)) (y (R := R) i)) =
      (X : I → MvPowerSeries I R) := by
    funext i
    simp [y, subst_X diagonal_ok, diagonal]
  rw [h, subst_self]
  rfl

def hCoeff (i j : I) (F : MvPowerSeries I R) : PairSeries R I :=
  subst (back (R := R))
    (average (k := k) j (average (k := k) i (subst (shift (R := R)) F)))

omit [CharZero k] in
theorem b_diagonal (i : I) (F : MvPowerSeries I R) :
    subst (diagonal (R := R)) (b (k := k) F i) = coordDeriv (R := R) i F := by
  rw [b, diagonal_back, average_shift_diag, diagonal_y]

theorem hCoeff_diagonal (i j : I) (F : MvPowerSeries I R) :
    subst (diagonal (R := R)) (hCoeff (k := k) i j F) =
      ((2 : k)⁻¹) • coordDeriv (R := R) j (coordDeriv (R := R) i F) := by
  rw [hCoeff, diagonal_back, average_shift_hessian,
    subst_smul diagonal_ok, diagonal_y]

/-- Equality bᵢ = Fᵢ(y) + Σ(zⱼ−yⱼ)hᵢⱼ in original coordinates. -/
theorem b_decomposition (i : I) (F : MvPowerSeries I R) :
    b (k := k) F i = subst (y (R := R)) (coordDeriv (R := R) i F) +
      ∑ j : I, (z (R := R) j - y (R := R) j) * hCoeff (k := k) i j F := by
  let T := average (k := k) i (subst (shift (R := R)) F)
  have decomp : T = cut T + ∑ j : I, X (Sum.inl j) * average (k := k) j T := by
    apply sub_eq_zero.mp
    rw [← sub_sub, factor (k := k) T, sub_self]
  have hh := congrArg (substAlgHom (R := R) (back_ok (R := R) (I := I))) decomp
  simp only [map_add, map_sum, map_mul] at hh
  simpa only [T, substAlgHom_apply, average_shift_diag, back_y,
    subst_X back_ok, back, b, hCoeff] using hh

#print axioms coord_X
#print axioms polynomial_rule
#print axioms shift_rule
#print axioms average_shift_hessian
#print axioms b_diagonal
#print axioms hCoeff_diagonal
#print axioms b_decomposition

end

end HigherReconstruction.FormalShiftDerivatives
