import HigherReconstruction.DiagonalExteriorPeak

/-! # A uniform nilpotence bound for the positive exterior filtration -/
namespace HigherReconstruction.DiagonalExterior
noncomputable section
open CompletedDiagonalOperators KoszulExteriorCone
variable {R I : Type*} [CommRing R] [DecidableEq I]
    {r s : ℕ} {x y : Ext R (I → R)}

theorem word_append (R : Type*) [CommRing R] (u v : List I) :
    word R u * word R v = word R (u++v) := by
  induction u with
  | nil => rw [word,one_mul,List.nil_append]
  | cons i u h => rw [word,mul_assoc,h,List.cons_append,word]

theorem word_repeated (R : Type*) [CommRing R] {l : List I} (h : ¬ l.Nodup) :
    word R l = 0 := by
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons i l ih =>
    rw [word]
    by_cases hi : i ∈ l
    · exact word_kills l i hi
    · rw [ih (fun hl => h (List.nodup_cons.mpr ⟨hi,hl⟩)),mul_zero]

inductive High (r : ℕ) : Ext R (I → R) → Prop where
  | zero : High r 0
  | basic (l : List I) : r ≤ l.length → High r (word R l)
  | add {x y} : High r x → High r y → High r (x+y)
  | scalar {x} (a : R) : High r x → High r (a • x)

theorem High.mul (h : High r x) (g : High s y) : High (r+s) (x*y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih jh => rw [add_mul]; exact ih.add jh
  | scalar a _ ih => rw [smul_mul_assoc]; exact .scalar a ih
  | basic l hl =>
    induction g with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih jh => rw [mul_add]; exact ih.add jh
    | scalar a _ ih => rw [mul_smul_comm]; exact .scalar a ih
    | basic m hm =>
      rw [word_append]
      exact .basic _ (by rw [List.length_append]; omega)

theorem High.weaken (h : High r x) (e : s ≤ r) : High s x := by
  induction h with
  | zero => exact .zero
  | basic l hl => exact .basic l (le_trans e hl)
  | add _ _ i j => exact i.add j
  | scalar a _ i => exact i.scalar a

theorem High.end_zero [Fintype I] (h : High r x) (e : Fintype.card I < r) : x = 0 := by
  induction h with
  | zero => rfl
  | basic l hl => exact word_repeated _ (fun hs => (not_lt.mpr hs.length_le_card) (lt_of_lt_of_le e hl))
  | add _ _ ih jh => rw [ih,jh,add_zero]
  | scalar a _ ih => rw [ih,smul_zero]

variable [Fintype I]

theorem High.vector (v : I → R) : High 1 (ExteriorAlgebra.ι R v) := by
  rw [pi_eq_sum_univ' v,map_sum]
  suffices ∀ s : Finset I, High 1 (∑ i ∈ s,
      ExteriorAlgebra.ι R (v i • (Pi.single i 1 : I → R))) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_smul]
    apply High.add _ ih
    apply High.scalar
    simpa only [word,mul_one] using High.basic (R := R) (r := 1) [i] le_rfl

theorem High.all (x : Ext R (I → R)) : High 0 x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact .scalar _ (.basic [] le_rfl)
  | add _ _ h g => exact h.add g
  | ι_mul _ v h =>
    exact ((vector v).weaken (Nat.zero_le _)).mul h

theorem High.positive (x : Ext R (I → R)) :
    High 1 (x-algebraMap R _ (aug x)) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a => rw [AlgHom.commutes]; change High 1 ((algebraMap R (Ext R (I → R))) a - (algebraMap R (Ext R (I → R))) a); rw [sub_self]; exact .zero
  | add x y h g => rw [map_add,map_add,add_sub_add_comm]; exact h.add g
  | ι_mul x v _ =>
    change High 1 (ExteriorAlgebra.ι R v * x - algebraMap R _ (aug (ExteriorAlgebra.ι R v * x)))
    rw [map_mul,aug_ι,zero_mul,map_zero,sub_zero]
    exact (vector v).mul (all x)

theorem High.of_aug (h : aug x = 0) : High 1 x := by
  simpa only [h,map_zero,sub_zero] using positive x

#print axioms High.positive
#print axioms High.mul
#print axioms High.end_zero
end
end HigherReconstruction.DiagonalExterior
