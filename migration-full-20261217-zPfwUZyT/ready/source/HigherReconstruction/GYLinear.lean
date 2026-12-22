import HigherReconstruction.GYOrder

/-!
# Linear words give a canonical splitting of the first jet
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

def first (k J : Type u) [Field k] : Free k J →ₗ[k] (J → k) :=
  LinearMap.pi fun a => c k [a]

theorem first_eval (x : Free k J) (a : J) : first k J x a = c k [a] x := rfl

theorem two_iff (x : Free k J) : Van 2 x ↔ Van 1 x ∧ first k J x = 0 := by
  constructor
  · intro h
    exact ⟨h.mono (by decide),funext fun a => h [a] (by simp)⟩
  · rintro ⟨h,hf⟩ w hw
    cases w with
    | nil => exact h [] (by simp)
    | cons a w =>
      cases w with
      | nil => exact congrFun hf a
      | cons => simp only [List.length_cons] at hw;omega

variable [Fintype J]

def lin (k J : Type u) [Field k] [Fintype J] : (J → k) →ₗ[k] Free k J where
  toFun t := ∑ a : J, t a • letter k a
  map_add' := by intro x y;simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r t;simp [Finset.smul_sum,mul_smul]

theorem lin_eval (t : J → k) (w : List J) :
    c k w (lin k J t) = ∑ a : J, t a * (if w=[a] then 1 else 0) := by
  change c k w (∑ a : J, t a • letter k a) = _
  simp only [map_sum,map_smul,c_letter,smul_eq_mul]

theorem first_lin (t : J → k) : first k J (lin k J t) = t := by
  funext a
  simp [first_eval,lin_eval]

theorem lin_van (t : J → k) : Van 1 (lin k J t) := by
  intro w hw
  rw [lin_eval]
  cases w with
  | nil => simp
  | cons => simp at hw

theorem first_letter (k : Type u) [Field k] (a : J) :
    first k J (letter k a) = Pi.single a 1 := by
  funext b
  simp [first_eval,c_letter,Pi.single_apply]

theorem lin_single (k : Type u) [Field k] (a : J) : lin k J (Pi.single a 1) = letter k a := by
  change (∑ b:J, (Pi.single a (1:k) : J → k) b • letter k b) = _
  simp [Pi.single_apply,ite_smul]

theorem linear_part {x : Free k J} (hx : Van 1 x) : Van 2 (x-lin k J (first k J x)) := by
  rw [two_iff,map_sub,first_lin,sub_self]
  exact ⟨hx.sub (lin_van _),rfl⟩

#print axioms linear_part
#print axioms first_lin
end HigherReconstruction.PCDual.GZ.Jacobi
