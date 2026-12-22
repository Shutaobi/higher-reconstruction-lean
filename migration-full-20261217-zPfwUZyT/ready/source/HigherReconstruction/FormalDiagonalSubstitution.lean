import HigherReconstruction.FormalDividedDifference
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Exact coordinate substitution for Lemma 2.2

The two substitutions are performed by actual MvPowerSeries
algebra maps. First put a = z − y, form the averaged quotients
in the a,y variables, then substitute back. The independent period
s lives in the coefficient ring (in the paper R = k[s,s⁻¹]).
-/

namespace HigherReconstruction.FormalDiagonalSubstitution

open MvPowerSeries FormalSeriesPartial FormalDividedDifference

noncomputable section

variable {k R I : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Fintype I] [DecidableEq I]

abbrev PairSeries (R I : Type*) := Series R I I

def z (i : I) : PairSeries R I := X (Sum.inl i)
def y (i : I) : PairSeries R I := X (Sum.inr i)
def shift (i : I) : PairSeries R I := z i + y i

def back : I ⊕ I → PairSeries R I
  | .inl i => z i - y i
  | .inr i => y i

def mask : I ⊕ I → R
  | .inl _ => 0
  | .inr _ => 1

omit [DecidableEq I] in
theorem shift_ok : HasSubst (shift (R := R) (I := I)) := by
  exact hasSubst_of_constantCoeff_zero (fun i ↦ by simp [shift, z, y])

omit [DecidableEq I] in
theorem back_ok : HasSubst (back (R := R) (I := I)) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  cases i <;> simp [back, z, y]

omit [DecidableEq I] in
theorem mask_prod (m : Index (I ⊕ I)) :
    m.prod (fun s n ↦ mask (R := R) s ^ n) = if mass m = 0 then 1 else 0 := by
  by_cases h : mass m = 0
  · rw [if_pos h, Finsupp.prod]
    apply Finset.prod_eq_one
    intro s hs
    cases s with
    | inl i =>
      have hz := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
      simp only [hz, pow_zero]
    | inr i => exact one_pow _
  · rw [if_neg h, Finsupp.prod]
    have h' : ∃ i, m (Sum.inl i) ≠ 0 := by
      by_contra hh
      apply h
      exact Finset.sum_eq_zero fun j _ ↦ by
        by_contra hj
        exact hh ⟨j, hj⟩
    obtain ⟨i, hi⟩ := h'
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)

omit [DecidableEq I] in
theorem cut_is_subst (G : PairSeries R I) :
    cut G = subst (mask (R := R) (I := I) • (X : I ⊕ I → PairSeries R I)) G := by
  rw [← rescale_eq_subst]
  apply MvPowerSeries.ext
  intro m
  rw [coeff_cut, coeff_rescale, mask_prod]
  split_ifs <;> simp

omit [DecidableEq I] in
/-- On the diagonal a=0, the actual shifted F(y+a) reduces to F(y). -/
theorem cut_shift (F : MvPowerSeries I R) :
    cut (subst (shift (R := R)) F) = subst (y (R := R)) F := by
  rw [cut_is_subst, subst_comp_subst_apply shift_ok (HasSubst.smul_X _)]
  congr 1
  funext i
  simp [shift, y, z, subst_add (HasSubst.smul_X _), subst_X (HasSubst.smul_X _),
    mask]

omit [DecidableEq I] in
theorem back_shift (F : MvPowerSeries I R) :
    subst (back (R := R)) (subst (shift (R := R)) F) = subst (z (R := R)) F := by
  rw [subst_comp_subst_apply shift_ok back_ok]
  congr 1
  funext i
  simp [shift, y, z, subst_add back_ok, subst_X back_ok, back]

omit [DecidableEq I] in
theorem y_ok : HasSubst (y (R := R) (I := I)) :=
  hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)

omit [DecidableEq I] in
theorem back_y (F : MvPowerSeries I R) :
    subst (back (R := R)) (subst (y (R := R)) F) = subst (y (R := R)) F := by
  rw [subst_comp_subst_apply y_ok back_ok]
  congr 1
  funext i
  simp [y, subst_X back_ok, back]

omit [DecidableEq I] in
theorem back_constant (r : R) :
    subst (back (I := I) (R := R)) (MvPowerSeries.C r) = MvPowerSeries.C r :=
  (substAlgHom_apply back_ok (MvPowerSeries.C r)).symm.trans ((substAlgHom back_ok).commutes r)

/-- Original-coordinate representatives of the averaged quotients. -/
def b (F : MvPowerSeries I R) (i : I) : PairSeries R I :=
  subst (back (R := R)) (average (k := k) i (subst (shift (R := R)) F))

omit [DecidableEq I] in
/-- The literal potential factorization in the original z,y
coordinates, including the independent s term. No substitution
identity appears as a hypothesis. -/
theorem original_factor (F : MvPowerSeries I R) (s : R) :
    subst (z (R := R)) F - MvPowerSeries.C s * subst (y (R := R)) F =
      MvPowerSeries.C (1 - s) * subst (y (R := R)) F +
        ∑ i : I, (z (R := R) i - y (R := R) i) * b (k := k) F i := by
  have hf := congrArg (substAlgHom (R := R) (back_ok (R := R) (I := I)))
    (factor_with_period (k := k) (subst shift F) s)
  simp only [map_sub, map_mul, map_add, map_sum] at hf
  rw [map_sub]
  simpa only [substAlgHom_apply, back_constant, back_shift, cut_shift, back_y,
    subst_X back_ok, back, b] using hf

#print axioms mask_prod
#print axioms cut_shift
#print axioms back_shift
#print axioms original_factor

end

end HigherReconstruction.FormalDiagonalSubstitution
