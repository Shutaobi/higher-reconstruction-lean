import HigherReconstruction.DiagonalNormalStep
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

def delta (n : ℕ) : Outer k A (n+1) →ₗ[k] Outer k A n := d σ (n+1)
def insertAt (n : ℕ) (a : A) : Outer k A n →ₗ[k] Outer k A (n+1) := attach (n+1) a

theorem delta_lift (a x b : A) (w : Fin n → A) :
    delta σ n (insertAt n a (term x w b)) =
      step σ n (d σ n) a (term (representative (k:=k) (norm x)) w b) :=
  d_lift σ a x b w

theorem insert_left (a c : A) (z : Outer k A n) :
    left (n+1) c (insertAt n a z) = insertAt n (c*a) z := left_attach (n:=n+1) (k:=k) a c z

theorem insert_insert (a : A) (z : B k A n) :
    insertAt n a (attach n 1 z) = 0 := attach_attach a z

theorem term_insert (a b : A) (w : Fin (n+1) → A) :
    term (k:=k) a w b = insertAt n a (term (w 0) (rest w) b) :=
  as_attach _ _ _

/-- The signed recursion is independent of any section of A → A / k. -/
theorem d_attach (a : A) (z : Outer k A n) :
    delta σ n (insertAt n a z) = left n (σ a) z - attach n (σ a) (d σ n z) := by
  induction n generalizing a with
  | zero =>
    suffices e : (delta σ 0).comp (insertAt 0 a) = step σ 0 (d σ 0) a from
      LinearMap.congr_fun e z
    refine term_ext fun x w b => ?_
    rw [LinearMap.comp_apply,delta_lift]
    refine drop_rep _ _ _ ?_ _
    rw [step_apply,left_term,mul_one,d_zero,one_mul,attach_zero,show w = empty A from
      Subsingleton.elim _ _,sub_self]
  | succ n ih =>
    suffices e : (delta σ (n+1)).comp (insertAt (n+1) a) = step σ (n+1) (d σ (n+1)) a from
      LinearMap.congr_fun e z
    refine term_ext fun x w b => ?_
    rw [LinearMap.comp_apply,delta_lift]
    refine drop_rep _ _ _ ?_ _
    rw [step_apply,term_insert 1 b w,insert_left,mul_one]
    let t := term (k:=k) (w 0) (rest w) b
    change insertAt n (σ a) t - insertAt n (σ a) (delta σ n (insertAt n 1 t)) = 0
    rw [ih,map_one,left_one,map_sub,insert_insert,sub_zero,sub_self]

theorem contract (z : Outer k A n) :
    delta σ n (insertAt n 1 z) + attach n 1 (d σ n z) = z := by
  rw [d_attach,map_one,left_one,sub_add_cancel]

theorem split_diagonal (x : A) : d σ 0 (attach 0 1 x) = x := by
  rw [attach_zero,d_zero,one_mul]

#print axioms d_attach
#print axioms contract
#print axioms split_diagonal
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
