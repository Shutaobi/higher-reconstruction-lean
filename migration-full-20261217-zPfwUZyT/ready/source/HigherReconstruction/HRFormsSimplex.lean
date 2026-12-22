import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The algebra of polynomial forms on the affine n-simplex.  No completion
in polynomial degree.  The two families of generators are tᵢ and dtᵢ.
We present this as an associative algebra modulo the barycentric and
graded-commutation relations. Over a characteristic-zero field the last
relation in particular forces the squares of the dtᵢ to be zero.
-/
noncomputable section
namespace HigherReconstruction.HRForms
open Finset
variable {k : Type} [Field k] {n m a : ℕ}

abbrev Family (n : ℕ) := Fin (n+1) × Bool
abbrev Words (k : Type) [Field k] (n : ℕ) := FreeAlgebra k (Family n)

def g (k : Type) [Field k] (i : Fin (n+1)) (b : Bool) : Words k n :=
  FreeAlgebra.ι k (i,b)

inductive Rel (k : Type) [Field k] (n : ℕ) : Words k n → Words k n → Prop where
  | tt (i j : Fin (n+1)) : Rel k n (g k i false * g k j false) (g k j false * g k i false)
  | td (i j : Fin (n+1)) : Rel k n (g k i false * g k j true) (g k j true * g k i false)
  | dd (i j : Fin (n+1)) : Rel k n (g k i true * g k j true) (-(g k j true * g k i true))
  | sumT : Rel k n (∑ i : Fin (n+1), g k i false) 1
  | sumD : Rel k n (∑ i : Fin (n+1), g k i true) 0

abbrev Forms (k : Type) [Field k] (n : ℕ) := RingQuot (Rel k n)
def x (k : Type) [Field k] (i : Fin (n+1)) (b : Bool) : Forms k n :=
  RingQuot.mkAlgHom k (Rel k n) (g k i b)

variable (k) in
theorem tt (i j : Fin (n+1)) : x k i false * x k j false = x k j false * x k i false := by
  simpa only [x,map_mul] using RingQuot.mkAlgHom_rel k (Rel.tt (k:=k) i j)

variable (k) in
theorem td (i j : Fin (n+1)) : x k i false * x k j true = x k j true * x k i false := by
  simpa only [x,map_mul] using RingQuot.mkAlgHom_rel k (Rel.td (k:=k) i j)

variable (k) in
theorem dd (i j : Fin (n+1)) : x k i true * x k j true = -(x k j true * x k i true) := by
  simpa only [x,map_mul,map_neg] using RingQuot.mkAlgHom_rel k (Rel.dd (k:=k) i j)

variable (k n) in
theorem sumT : (∑ i : Fin (n+1), x k i false) = 1 := by
  simpa only [x,map_sum,map_one] using RingQuot.mkAlgHom_rel k (Rel.sumT (k:=k) (n:=n))

variable (k n) in
theorem sumD : (∑ i : Fin (n+1), x k i true) = 0 := by
  simpa only [x,map_sum,map_zero] using RingQuot.mkAlgHom_rel k (Rel.sumD (k:=k) (n:=n))

section
variable {A : Type} [Ring A] [Algebra k A]
structure Admissible (f : Fin (n+1) → Bool → A) : Prop where
  tt : ∀ i j, f i false * f j false = f j false * f i false
  td : ∀ i j, f i false * f j true = f j true * f i false
  dd : ∀ i j, f i true * f j true = -(f j true * f i true)
  sumT : (∑ i, f i false) = 1
  sumD : (∑ i, f i true) = 0

def descend (f : Fin (n+1) → Bool → A) (h : Admissible f) : Forms k n →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Function.uncurry f),by
    intro u v w
    cases w with
    | tt i j => simpa only [map_mul,g,FreeAlgebra.lift_ι_apply,Function.uncurry_apply_pair] using h.tt i j
    | td i j => simpa only [map_mul,g,FreeAlgebra.lift_ι_apply,Function.uncurry_apply_pair] using h.td i j
    | dd i j => simpa only [map_mul,map_neg,g,FreeAlgebra.lift_ι_apply,Function.uncurry_apply_pair] using h.dd i j
    | sumT => simpa only [map_sum,map_one,g,FreeAlgebra.lift_ι_apply,Function.uncurry_apply_pair] using h.sumT
    | sumD => simpa only [map_sum,map_zero,g,FreeAlgebra.lift_ι_apply,Function.uncurry_apply_pair] using h.sumD⟩

@[simp] theorem descend_x (f : Fin (n+1) → Bool → A) (h : Admissible f) (i : Fin (n+1)) (b : Bool) :
    descend f h (x k i b) = f i b := by
  rw [descend,x,RingQuot.liftAlgHom_mkAlgHom_apply,g,FreeAlgebra.lift_ι_apply]
  rfl

theorem alg_ext {f h : Forms k n →ₐ[k] A} (e : ∀ i b, f (x k i b) = h (x k i b)) : f = h := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext y
  exact e y.1 y.2

theorem generate {P : Forms k n → Prop}
    (c : ∀ a : k, P (algebraMap k (Forms k n) a))
    (t : ∀ i b, P (x k i b))
    (m : ∀ u v, P u → P v → P (u*v))
    (s : ∀ u v, P u → P v → P (u+v))
    (z : Forms k n) : P z := by
  obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k n) z
  induction w using FreeAlgebra.induction with
  | grade0 a => rw [AlgHom.commutes]; exact c a
  | grade1 y => exact t y.1 y.2
  | mul u v hu hv => rw [map_mul]; exact m _ _ hu hv
  | add u v hu hv => rw [map_add]; exact s _ _ hu hv
end

variable (k) (θ : Fin (m+1) → Fin (n+1))
def fiber (i : Fin (n+1)) (b : Bool) : Forms k m :=
  ∑ j, if θ j = i then x k j b else 0

theorem fiber_sum (b : Bool) : ∑ i, fiber k θ i b = ∑ j : Fin (m+1), x k j b := by
  unfold fiber
  rw [sum_comm]
  simp

theorem fiber_ok : Admissible (fiber k θ) where
  tt i j := by
    unfold fiber
    rw [sum_mul,sum_mul,sum_congr rfl (fun a _ => mul_sum _ _ _),sum_congr rfl (fun a _ => mul_sum _ _ _),sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    by_cases p : θ a = i <;> by_cases q : θ b = j <;> simp [p,q,tt k a b]
  td i j := by
    unfold fiber
    rw [sum_mul,sum_mul,sum_congr rfl (fun a _ => mul_sum _ _ _),sum_congr rfl (fun a _ => mul_sum _ _ _),sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    by_cases p : θ a = i <;> by_cases q : θ b = j <;> simp [p,q,td k a b]
  dd i j := by
    unfold fiber
    rw [sum_mul,sum_mul,sum_congr rfl (fun a _ => mul_sum _ _ _),sum_congr rfl (fun a _ => mul_sum _ _ _),sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    by_cases p : θ a = i <;> by_cases q : θ b = j <;> simp [p,q,dd k a b]
  sumT := (fiber_sum k θ false).trans (sumT k m)
  sumD := (fiber_sum k θ true).trans (sumD k m)

def pull : Forms k n →ₐ[k] Forms k m := descend (fiber k θ) (fiber_ok k θ)
@[simp] theorem pull_x (i : Fin (n+1)) (b : Bool) : pull k θ (x k i b) = fiber k θ i b :=
  descend_x _ _ _ _

theorem pull_id : pull k (id : Fin (n+1) → Fin (n+1)) = AlgHom.id k (Forms k n) := by
  apply alg_ext
  intro i b
  simp [fiber]

theorem pull_comp (φ : Fin (a+1) → Fin (m+1)) :
    (pull k φ).comp (pull k θ) = pull k (θ ∘ φ) := by
  apply alg_ext
  intro i b
  rw [AlgHom.comp_apply,pull_x,pull_x,fiber,← sum_filter,map_sum]
  simp only [pull_x,fiber,Function.comp_apply]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp

#print axioms pull_id
#print axioms pull_comp
#print axioms pull_x
end HigherReconstruction.HRForms
