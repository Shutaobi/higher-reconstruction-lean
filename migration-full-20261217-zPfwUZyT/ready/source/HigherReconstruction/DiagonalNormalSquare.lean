import HigherReconstruction.DiagonalNormalRecursion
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

theorem d_left (a : A) (z : Outer k A (n+1)) :
    delta σ n (left (n+1) a z) = left n (σ a) (delta σ n z) := by
  suffices e : (delta σ n).comp (left _ a) = (left _ (σ a)).comp (delta σ n) from
    LinearMap.congr_fun e z
  refine term_ext fun x w b => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,term_insert x b w,insert_left,d_attach,
    d_attach,map_mul,map_sub,left_mul,left_attach]

theorem insert_term (a x b : A) (w : Fin n → A) :
    insertAt (k:=k) n a (term x w b) = term a (Fin.cons x w : Fin (n+1) → A) b :=
  attach_term _ _ _ _

theorem bottom (a x b : A) (w : Fin 0 → A) :
    delta σ 0 (insertAt 0 a (term x w b)) =
      term (σ a*x) w b - term (σ a) (empty A) (x*b) := by
  rw [d_attach,left_term,attach_zero,d_zero]

theorem d_next (a : A) (z : Outer k A (n+1)) :
    delta σ (n+1) (insertAt (n+1) a z) =
      left (n+1) (σ a) z - insertAt n (σ a) (delta σ n z) := d_attach σ a z

theorem epsilon_delta (z : Outer k A 1) : epsilon (delta σ 0 z) = 0 := by
  suffices e : epsilon.comp (delta σ 0) = 0 from LinearMap.congr_fun e z
  refine term_ext fun a w b => ?_
  rw [LinearMap.comp_apply,term_insert a b w,bottom,map_sub,epsilon_term,epsilon_term,
    mul_assoc,sub_self,LinearMap.zero_apply]

theorem d_square (z : Outer k A (n+2)) :
    delta σ n (delta σ (n+1) z) = 0 := by
  induction n with
  | zero =>
    suffices e : (delta σ 0).comp (delta σ 1) = 0 from LinearMap.congr_fun e z
    refine term_ext fun a w b => ?_
    rw [LinearMap.comp_apply,term_insert a b w,d_next,map_sub,d_left,d_attach,
      LinearMap.zero_apply]
    let t := term (k:=k) (w 0) (rest w) b
    have h : d σ 0 (delta σ 0 t) = (0:A) := epsilon_delta σ t
    rw [h,map_zero,sub_zero,sub_self]
  | succ n ih =>
    suffices e : (delta σ (n+1)).comp (delta σ (n+2)) = 0 from LinearMap.congr_fun e z
    refine term_ext fun a w b => ?_
    rw [LinearMap.comp_apply,term_insert a b w,d_next,map_sub,d_left,d_next,ih,map_zero,
      sub_zero,sub_self,LinearMap.zero_apply]

#print axioms d_left
#print axioms epsilon_delta
#print axioms d_square
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
