import HigherReconstruction.GJTheorem

/-!
# Minimality gives the actual containment in the closed square of the arrow ideal
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

def vanish (k J : Type u) [Field k] (n : ℕ) : Submodule k (Series k J) where
  carrier := {P | Valid P ∧ ∀ w : List J, w.length < n → readList k J P w = 0}
  zero_mem' := ⟨(valid k J).zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨(valid k J).add_mem hx hy,fun w hw =>
      by rw [map_add,Pi.add_apply,hx' _ hw,hy' _ hw,add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨(valid k J).smul_mem c hx,fun w hw =>
      by rw [map_smul,Pi.smul_apply,hx' _ hw,smul_zero]⟩

theorem vanish_product {P Q : Series k J} {m n : ℕ}
    (hp : P ∈ vanish k J m) (hq : Q ∈ vanish k J n) :
    times P Q ∈ vanish k J (m+n) := by
  refine ⟨Graded.times hp.1 hq.1,?_⟩
  intro w hw
  rw [convolution_value hp.1 hq.1,sumCuts_congr (g:=fun _ _ => 0) w,sumCuts_zero]
  intro l t he
  have h : l.length+t.length=w.length := List.length_append.symm.trans (congrArg List.length he)
  by_cases hlt : l.length<m
  · rw [hp.2 _ hlt,zero_mul]
  · rw [hq.2 t (by omega),mul_zero]

theorem vanish_zero {P : Series k J} (hp : Valid P) : P ∈ vanish k J 0 :=
  ⟨hp,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem vanish_closed (k J : Type u) [Field k] (n : ℕ) :
    ClosedIdeal (order J) (vanish k J n) where
  graded := fun _ h => h.1
  left := fun _ _ hp hq => by simpa only [zero_add] using vanish_product (vanish_zero hp) hq
  right := fun _ _ hp hq => by simpa only [add_zero] using vanish_product hp (vanish_zero hq)
  closed := by
    intro P hp ha
    obtain ⟨Q,hq,he⟩ := ha n
    refine ⟨hp,?_⟩
    intro w hw
    have h := he w hw
    rw [weightLength] at h
    exact h.symm.trans (hq.2 w hw)

theorem jac_minimal {W : Series k J} (h : Normal (bouquet J) W) : jac (order J) W ≤ vanish k J 2 := by
  apply jac_le (vanish_closed k J 2)
  intro a
  refine ⟨dCyc_graded a (graded _ _ h),?_⟩
  intro w hw
  change deriv k a (W (w.length+1)) w = 0
  rw [minimal _ h (w.length+1) (by omega),map_zero];rfl

#print axioms vanish_product
#print axioms vanish_closed
#print axioms jac_minimal
end HigherReconstruction.PCDual.GZ.Jacobi
