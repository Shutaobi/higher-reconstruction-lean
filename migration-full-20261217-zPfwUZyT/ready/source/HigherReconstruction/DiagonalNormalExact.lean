import HigherReconstruction.DiagonalNormalSquare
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

theorem right_insert (a b : A) (z : Outer k A n) :
    right (n+1) b (insertAt n a z) = insertAt n a (right n b z) := by
  suffices e : (right (k:=k) (n+1) b).comp (insertAt n a) =
      (insertAt n a).comp (right n b) from LinearMap.congr_fun e z
  refine term_ext fun x w y => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,insert_term,right_term,right_term,insert_term]

theorem d_right (c : A) (z : Outer k A (n+1)) :
    delta σ n (right (n+1) c z) = right n c (delta σ n z) := by
  induction n with
  | zero =>
    suffices e : (delta σ 0).comp (right _ c) = (right _ c).comp (delta σ 0) from
      LinearMap.congr_fun e z
    refine term_ext fun a w b => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,term_insert a b w,right_insert,
      right_term,bottom,bottom,map_sub,right_term,right_term,mul_assoc]
  | succ n ih =>
    suffices e : (delta σ (n+1)).comp (right _ c) = (right _ c).comp (delta σ (n+1)) from
      LinearMap.congr_fun e z
    refine term_ext fun a w b => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,term_insert a b w,right_insert,d_next,
      d_next,ih,left_right,map_sub,right_insert]

theorem epsilon_outer (a b : A) (z : Outer k A 0) :
    epsilon (left 0 a (right 0 b z)) = a * epsilon z * b := by
  let f := (LinearMap.mul k A).flip b
  let g := LinearMap.mul k A a
  suffices e : epsilon.comp ((left 0 a).comp (right 0 b)) = f.comp (g.comp epsilon) from
    LinearMap.congr_fun e z
  refine term_ext fun x w y => ?_
  simp only [LinearMap.comp_apply,left_term,right_term,epsilon_term]
  change (a*x)*(y*b) = a*(x*y)*b
  simp only [mul_assoc]

theorem contract_bottom (z : Outer k A 0) :
    delta σ 0 (insertAt 0 1 z) + term 1 (empty A) (epsilon z) = z :=
  contract σ z

theorem contract_next (z : Outer k A (n+1)) :
    delta σ (n+1) (insertAt (n+1) 1 z) + insertAt n 1 (delta σ n z) = z :=
  contract σ z

theorem lift_bottom (z : Outer k A 0) :
    epsilon z = 0 ↔ ∃ y, delta σ 0 y = z := by
  constructor
  · intro h
    refine ⟨insertAt 0 1 z,?_⟩
    have e := contract_bottom σ z
    rw [h,term,outer,TensorProduct.tmul_zero,TensorProduct.tmul_zero,add_zero] at e
    exact e
  · rintro ⟨y,rfl⟩
    exact epsilon_delta σ y

theorem lift_next (z : Outer k A (n+1)) :
    delta σ n z = 0 ↔ ∃ y, delta σ (n+1) y = z := by
  constructor
  · intro h
    refine ⟨insertAt _ 1 z,?_⟩
    have e := contract_next σ z
    rwa [h,map_zero,add_zero] at e
  · rintro ⟨y,rfl⟩
    exact d_square σ y

#print axioms d_right
#print axioms epsilon_outer
#print axioms lift_bottom
#print axioms lift_next
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
