import HigherReconstruction.DiagonalNormalSplit
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

/-- The augmented zeroth term is A; B (n+1) has n suspended letters. -/
def B (k A : Type) [Field k] [Ring A] [Algebra k A] : ℕ → Type
  | 0 => A
  | n+1 => Outer k A n

instance groupB : ∀ n, AddCommGroup (B k A n)
  | 0 => (inferInstance : AddCommGroup A)
  | n+1 => (inferInstance : AddCommGroup (Outer k A n))

instance modB : ∀ n, Module k (B k A n)
  | 0 => (inferInstance : Module k A)
  | n+1 => (inferInstance : Module k (Outer k A n))

def push (n : ℕ) : Outer k A n →ₗ[k] Word k A (n+1) ⊗[k] A :=
  ((separate k A n).symm.toLinearMap.rTensor A).comp
    ((TensorProduct.assoc k (Aug k A) (Word k A n) A).symm.toLinearMap.comp
      (norm.rTensor _))

theorem push_term (x b : A) (w : Fin n → A) :
    push (k:=k) n (term x w b) =
      letterTensor (Fin.cons x w : Fin (n+1) → A) ⊗ₜ[k] b := by
  simp only [push,term,outer,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,separate_cons]

def empty (A : Type) [Ring A] : Fin 0 → A := fun _ => 0

def attach : ∀ n, A →ₗ[k] B k A n →ₗ[k] Outer k A n
  | 0 => (TensorProduct.mk k A _).compl₂
      (TensorProduct.mk k (Word k A 0) A (letterTensor (empty A)))
  | n+1 => (TensorProduct.mk k A _).compl₂ (push n)

theorem attach_zero (a b : A) : attach (k:=k) 0 a b = term a (empty A) b := rfl

theorem attach_term (a x b : A) (w : Fin n → A) :
    attach (k:=k) (n+1) a (term x w b) = term a (Fin.cons x w : Fin (n+1) → A) b := by
  change a ⊗ₜ[k] push n (term x w b) = _
  rw [push_term]
  rfl

theorem as_attach (a b : A) (w : Fin (n+1) → A) :
    term (k:=k) a w b = attach (n+1) a (term (w 0) (rest w) b) := by
  rw [attach_term]
  have h : (Fin.cons (w 0) (rest w) : Fin (n+1) → A) = w := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  rw [h]

theorem push_unit (w : Word k A n) (b : A) :
    push n (outer 1 w b) = 0 := by
  simp only [push,outer,LinearMap.comp_apply,LinearMap.rTensor_tmul,norm_one,
    TensorProduct.zero_tmul,map_zero]

theorem attach_attach (a : A) (z : B k A n) :
    attach (n+1) a (attach n 1 z) = 0 := by
  cases n with
  | zero =>
    change a ⊗ₜ[k] push 0 (term 1 (empty A) z) = 0
    rw [term,push_unit,TensorProduct.tmul_zero]
  | succ n =>
    let F := (attach (k:=k) (n+2) a).comp (attach (n+1) 1)
    suffices e : F = 0 from LinearMap.congr_fun e z
    refine term_ext fun x w b => ?_
    change a ⊗ₜ[k] push (n+1) (attach (n+1) 1 (term x w b)) = 0
    rw [attach_term,term,push_unit,TensorProduct.tmul_zero]

#print axioms attach_term
#print axioms attach_attach
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
