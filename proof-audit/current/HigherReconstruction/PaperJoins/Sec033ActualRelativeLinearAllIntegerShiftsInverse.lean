import HigherReconstruction.PaperJoins.Sec033ActualOriginalStrictInputFixedPeriodNormalization

/-! A strictly normalized leading map which fixes the actual even
period commutes with every integer power, on all basis coefficients.
This also controls its inverse (needed in Taylor.adjusted); no
q-linearity or choice of a square root is used in the odd branch. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1100000

theorem relativeShift_injective33 (s : ℤ) :
    Function.Injective (shift (k:=k) (B:=A) s) := by
  intro x y h
  have e := congrArg (shift (-s)) h
  rw [shift_join,shift_join,add_neg_cancel,shift_zero,shift_zero] at e
  exact e

theorem relativeLinear_allShifts33 (L : Letters k (A×ℤ) ≃ₗ[k] Letters k (B×ℤ))
    (s : ℤ) (hs : ∀ x,L (shift s x)=shift s (L x)) (n : ℤ)
    (x : Letters k (A×ℤ)) :
    L (shift (s*n) x)=shift (s*n) (L x) := by
  have hN (m : ℕ) (x : Letters k (A×ℤ)) :
      L (shift (s*(m:ℤ)) x)=shift (s*(m:ℤ)) (L x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,mul_add,mul_one,←shift_join,hs,ih,shift_join]
  by_cases h : 0≤n
  · simpa only [Int.toNat_of_nonneg h] using hN n.toNat x
  · have hn : 0≤-n := by omega
    have e := hN (-n).toNat (shift (s*n) x)
    rw [Int.toNat_of_nonneg hn,shift_join,show s*n+s*(-n)=0 by ring,shift_zero] at e
    apply relativeShift_injective33 (s*(-n))
    rw [←e,shift_join,show s*n+s*(-n)=0 by ring,shift_zero]

theorem relativeLinear_inverseShifts33 (L : Letters k (A×ℤ) ≃ₗ[k] Letters k (B×ℤ))
    (s : ℤ) (hs : ∀ x,L (shift s x)=shift s (L x)) (n : ℤ)
    (x : Letters k (B×ℤ)) :
    L.symm (shift (s*n) x)=shift (s*n) (L.symm x) := by
  apply L.injective
  rw [L.apply_symm_apply,relativeLinear_allShifts33 L s hs n,L.apply_symm_apply]

theorem relativeArray_postInverse33 (L : Letters k (A×ℤ) ≃ₗ[k] Letters k (B×ℤ))
    (s : ℤ) (hs : ∀ x,L (shift s x)=shift s (L x))
    (c : List (A×ℤ)→Letters k (B×ℤ)) (hc : RelativePeriodArray33 s c) :
    RelativePeriodArray33 s (fun w=>L.symm (c w)) := by
  intro l r a i n
  change L.symm (c (l++(a,i+s*n)::r))=shift (s*n) (L.symm (c (l++(a,i)::r)))
  rw [hc l r a i n,relativeLinear_inverseShifts33 L s hs n]

#print axioms relativeLinear_allShifts33
#print axioms relativeArray_postInverse33
end HigherReconstruction.Characteristic.Unfold
