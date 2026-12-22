import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenCentredRead31
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Surjectivity of the native first-aerial chart onto the literal ARRTW
ordered centered section, not onto an unspecified ambient or compact
carrier. Zero real mean and unit squared moment determine a positive
affine representative uniquely; no geometry hypothesis is consumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators
variable {b n : ℕ}

def CF31ARRTWActualCenteredOpen (b n : ℕ) :=
  {U : CFConfPlus31 ℝ b n //
    (∑ p : CFDoubleLabels31 b n, (cf31DoubleOpenPoint U p).1) = 0 ∧
    (∑ p : CFDoubleLabels31 b n, (cf31DoubleOpenPoint U p).2) = 0 ∧
    (∑ p : CFDoubleLabels31 b n,
      ((cf31DoubleOpenPoint U p).1^2 + (cf31DoubleOpenPoint U p).2^2)) = 1}

theorem cf31ARRTWActualCentered_fixed31 (U : CF31ARRTWActualCenteredOpen b n) :
    cf31ARRTWOpenCentred U.val = U.val := by
  rcases U with ⟨U, h⟩
  have hmean : cf31ARRTWOpenMean U = 0 := by
    change (∑ p : CFDoubleLabels31 b n, (cf31DoubleOpenPoint U p).1) /
      (Fintype.card (CFDoubleLabels31 b n) : ℝ) = 0
    rw [h.1, zero_div]
  have hm : cf31ARRTWOpenSqMoment U = 1 := by
    unfold cf31ARRTWOpenSqMoment
    rw [hmean]
    simpa only [sub_zero] using h.2.2
  have hs : cf31ARRTWOpenScale U = 1 := by
    unfold cf31ARRTWOpenScale
    rw [hm, Real.sqrt_one, inv_one]
  apply CFConfPlus31.ext
  · funext i
    exact (cf31ARRTWOpenCentred_point31 U (.inl i)).trans
      (by simp only [hs, hmean, sub_zero, one_mul, cf31DoubleOpenPoint])
  · funext j
    have H := congrArg Prod.fst (cf31ARRTWOpenCentred_point31 U (.inr (.inr j)))
    simpa only [hs, hmean, sub_zero, one_mul, cf31DoubleOpenPoint] using H

theorem cf31ARRTWActualCentered_sameOrbit_unique31 (U V : CF31ARRTWActualCenteredOpen b n)
    (E : cfNormalizeAffine31 U.val = cfNormalizeAffine31 V.val) : U = V := by
  obtain ⟨p, hp⟩ := (cfOriginalConfAffineOrbit_iff31 U.val V.val).mpr E
  let a := p.val.1
  let s := p.val.2
  let J := CFDoubleLabels31 b n
  let x : J → ℝ := fun i => (cf31DoubleOpenPoint U.val i).1
  let y : J → ℝ := fun i => (cf31DoubleOpenPoint U.val i).2
  let Z := cf31DoubleOpenPoint V.val
  let N : ℝ := Fintype.card J
  letI : Nonempty J := ⟨.inl (0 : Fin (b+1))⟩
  have hn : N ≠ 0 := by
    have hc : 0 < Fintype.card J := Fintype.card_pos
    exact ne_of_gt (Nat.cast_pos.mpr hc)
  have hr (i : J) : (Z i).1 = a + s*x i := by
    change (cf31DoubleOpenPoint V.val i).1 = p.val.1 + p.val.2*(cf31DoubleOpenPoint U.val i).1
    rw [← hp]
    rcases i with i | i
    · rfl
    · rcases i with i | j <;> rfl
  have hi (i : J) : (Z i).2 = s*y i := by
    change (cf31DoubleOpenPoint V.val i).2 = p.val.2*(cf31DoubleOpenPoint U.val i).2
    rw [← hp]
    rcases i with i | i
    · rfl
    · rcases i with i | j
      · change -(s*(U.val.air i).2) = s*(-(U.val.air i).2)
        ring
      · change (0:ℝ) = s*0
        exact (mul_zero s).symm
  have hx : (∑ i, x i) = 0 := U.property.1
  have hv : (∑ i, (Z i).1) = 0 := V.property.1
  have hc : (∑ _i : J, a) = N*a := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have na : N*a = 0 := by
    calc
      _ = ∑ i : J, a := hc.symm
      _ = (∑ _i : J, a) + s * (∑ i, x i) := by rw [hx, mul_zero, add_zero]
      _ = ∑ i, (a + s*x i) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i, (Z i).1 := Finset.sum_congr rfl fun i _ => (hr i).symm
      _ = 0 := hv
  have ha : a = 0 := (mul_eq_zero.mp na).resolve_left hn
  have hu : (∑ i, ((x i)^2 + (y i)^2)) = 1 := U.property.2.2
  have hV : (∑ i, ((Z i).1^2 + (Z i).2^2)) = 1 := V.property.2.2
  have hs' : s^2 = 1 := by
    calc
      _ = s^2 * (∑ i, ((x i)^2 + (y i)^2)) := by rw [hu, mul_one]
      _ = ∑ i, s^2 * ((x i)^2 + (y i)^2) := Finset.mul_sum _ _ _
      _ = ∑ i, ((Z i).1^2 + (Z i).2^2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i, hi i, ha, zero_add]
        ring
      _ = 1 := hV
  have hpos : 0 < s := p.property
  have hprod : (s-1)*(s+1) = 0 := by
    calc
      _ = s^2 - 1 := by ring
      _ = 0 := by rw [hs', sub_self]
  have hsn : s+1 ≠ 0 := ne_of_gt (add_pos hpos zero_lt_one)
  have hs : s = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsn)
  apply Subtype.ext
  apply CFConfPlus31.ext
  · funext i
    apply Prod.ext
    · change x (.inl i) = (Z (.inl i)).1
      rw [hr, ha, hs, zero_add, one_mul]
    · change y (.inl i) = (Z (.inl i)).2
      rw [hi, hs, one_mul]
  · funext j
    change x (.inr (.inr j)) = (Z (.inr (.inr j))).1
    rw [hr, ha, hs, zero_add, one_mul]

def cf31ARRTWActualCenteredOpenEquiv31 : OpenChart ℝ b n ≃ CF31ARRTWActualCenteredOpen b n where
  toFun x := ⟨cf31ARRTWOpenSectionRaw x,
    cf31ARRTWOpenCentred_moments31 (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x)⟩
  invFun U := cfNormalizeAffine31 U.val
  left_inv := cf31ARRTWOpenSectionRaw_normalize31
  right_inv U := by
    apply cf31ARRTWActualCentered_sameOrbit_unique31
    exact cf31ARRTWOpenSectionRaw_normalize31 (cfNormalizeAffine31 U.val)

#print axioms cf31ARRTWActualCentered_fixed31
#print axioms cf31ARRTWActualCentered_sameOrbit_unique31
#print axioms cf31ARRTWActualCenteredOpenEquiv31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
