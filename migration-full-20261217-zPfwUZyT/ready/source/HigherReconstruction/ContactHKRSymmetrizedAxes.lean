import HigherReconstruction.ContactHKRTrueAxis

/-! Algebraic averaging over actual normalized coordinate words. This
calculates the sign-free suspended part of the comparison (at most one
period tag), and the invariant product of the one/unity and u factors.
The precise CF analytic Taylor sign convention is a separate adapter. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open Finset
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [CharZero k] [Fintype I] in
theorem list_axis_product (v : List (Option I)) :
    (v.map (axisValue (k:=k))).prod = (axis k (none : Option I)) ^ v.count none := by
  induction v with
  | nil => simp
  | cons c v ih =>
    cases c with
    | none => simp [axisValue,ih,pow_succ']
    | some i => simp [axisValue,ih]

omit [CharZero k] [Fintype I] in
theorem count_option_rename {n : ℕ} (word : Fin n → Option I) (e : Equiv.Perm (Fin n)) :
    (List.ofFn (word ∘ e)).count none = (List.ofFn word).count none := by
  classical
  have H (w : Fin n → Option I) : (List.ofFn w).count none = countColor w none := by
    rw [List.ofFn_eq_map,List.count,List.countP_map,List.countP_eq_length_filter,countColor]
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
    congr 1
    ext j
    simp
  rw [H,H,countColor_rename]

omit [CharZero k] [Fintype I] in
theorem axisValue_rename {n : ℕ} (word : Fin n → Option I) (e : Equiv.Perm (Fin n)) :
    diagonalValue (axisValue (k:=k)) (word ∘ e) = diagonalValue (axisValue (k:=k)) word := by
  have H (w : Fin n → Option I) :
      diagonalValue (axisValue (k:=k)) w = (axis k (none : Option I)) ^ (List.ofFn w).count none := by
    simpa only [List.map_ofFn,Function.comp_def,diagonalValue] using
      (list_axis_product (k:=k) (List.ofFn w))
  rw [H,H,count_option_rename]

def averageAxis (P : Palette k I) {n : ℕ} (word : Fin n → Option I) :
    Word k (Exterior k I) n →ₗ[k] Exterior k I :=
  ((n.factorial:k)⁻¹) •
    ∑ e : Equiv.Perm (Fin n), orderedCoordinate (trueRead P) (word ∘ e)

theorem averageAxis_self (P : Palette k I) {n : ℕ} (word : Fin n → Option I) :
    averageAxis P word (divided word (axis k)) = diagonalValue (axisValue (k:=k)) word := by
  classical
  rw [averageAxis,LinearMap.smul_apply,LinearMap.sum_apply]
  have h (e : Equiv.Perm (Fin n)) :
      orderedCoordinate (trueRead P) (word ∘ e) (divided word (axis k)) =
        diagonalValue (axisValue (k:=k)) word := by
    rw [← divided_rename word (axis k) e]
    rw [(true_axis_pair P (word ∘ e) (word ∘ e)).1,axisValue_rename]
  simp only [h,sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul k,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero n)),one_smul]

theorem averageAxis_other (P : Palette k I) {n : ℕ} (word labels : Fin n → Option I)
    (h : ∀ e : Equiv.Perm (Fin n), word ≠ labels ∘ e) :
    averageAxis P word (divided labels (axis k)) = 0 := by
  classical
  rw [averageAxis,LinearMap.smul_apply,LinearMap.sum_apply]
  have H (e : Equiv.Perm (Fin n)) :
      orderedCoordinate (trueRead P) (word ∘ e) (divided labels (axis k)) = 0 := by
    apply (true_axis_pair P labels (word ∘ e)).2
    intro p hp
    apply h (e.symm.trans p)
    funext j
    have hp' := congrFun hp (e.symm j)
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using hp'
  simp [H]

#print axioms averageAxis_self
#print axioms averageAxis_other
end HigherReconstruction.ContactFormal.HKR
