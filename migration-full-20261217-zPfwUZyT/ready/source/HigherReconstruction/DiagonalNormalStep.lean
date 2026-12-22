import HigherReconstruction.DiagonalNormalActions
import HigherReconstruction.DiagonalNormalFold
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

variable (σ : A →ₐ[k] A)

def step (n : ℕ) (f : Outer k A n →ₗ[k] B k A n) :
    A →ₗ[k] Outer k A n →ₗ[k] Outer k A n where
  toFun a := left n (σ a) - (attach n (σ a)).comp f
  map_add' a b := by
    apply LinearMap.ext
    intro z
    simp only [map_add,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply]
    abel
  map_smul' c a := by
    apply LinearMap.ext
    intro z
    simp only [map_smul,RingHom.id_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      LinearMap.comp_apply,smul_sub]

theorem step_apply (f : Outer k A n →ₗ[k] B k A n) (a : A) (z : Outer k A n) :
    step σ n f a z = left n (σ a) z - attach n (σ a) (f z) := rfl

/-- The signed differential including its length-zero augmentation. -/
def d : ∀ n, Outer k A n →ₗ[k] B k A n
  | 0 => epsilon
  | n+1 => (TensorProduct.lift (step σ n (d n))).comp (fold n)

theorem d_zero (a b : A) (w : Fin 0 → A) :
    d σ 0 (term a w b) = a*b := epsilon_term a b w

theorem d_lift (a x b : A) (w : Fin n → A) :
    d σ (n+1) (attach (n+1) a (term x w b)) =
      step σ n (d σ n) a (term (representative (k:=k) (norm x)) w b) := by
  rw [attach_term]
  change TensorProduct.lift (step σ n (d σ n)) (fold n (term a (Fin.cons x w : Fin (n+1) → A) b)) = _
  rw [fold_term,rest_cons,Fin.cons_zero,TensorProduct.lift.tmul]

def headSlot (w : Fin n → A) (b : A) : A →ₗ[k] Outer k A n :=
  (TensorProduct.mk k A _).flip (letterTensor w ⊗ₜ[k] b)

theorem head_apply (w : Fin n → A) (a b : A) :
    headSlot (k:=k) w b a = term a w b := rfl

theorem drop_rep {W : Type} [AddCommGroup W] [Module k W]
    (f : Outer k A n →ₗ[k] W) (w : Fin n → A) (b : A) (h : f (term 1 w b) = 0) (x : A) :
    f (term (representative (k:=k) (norm x)) w b) = f (term x w b) := by
  obtain ⟨c,e⟩ := diff_scalar (k:=k) x
  have u := congrArg (f.comp (headSlot w b)) e
  rw [map_sub,map_smul] at u
  simp only [LinearMap.comp_apply,head_apply,h,smul_zero] at u
  exact sub_eq_zero.mp u

#print axioms d_lift
#print axioms drop_rep
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
