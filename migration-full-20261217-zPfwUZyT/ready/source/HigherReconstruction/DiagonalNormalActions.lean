import HigherReconstruction.DiagonalNormalInsert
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

def left (n : ℕ) : A →ₗ[k] Outer k A n →ₗ[k] Outer k A n where
  toFun c := (LinearMap.mul k A c).rTensor _
  map_add' x y := by
    refine term_ext fun a w b => ?_
    simp only [LinearMap.add_apply,term,outer,LinearMap.rTensor_tmul,map_add,TensorProduct.add_tmul]
  map_smul' r x := by
    refine term_ext fun a w b => ?_
    simp only [RingHom.id_apply,LinearMap.smul_apply,term,outer,LinearMap.rTensor_tmul,
      map_smul,TensorProduct.smul_tmul']

def right (n : ℕ) (c : A) : Outer k A n →ₗ[k] Outer k A n :=
  (((LinearMap.mul k A).flip c).lTensor _).lTensor _

theorem left_term (a c b : A) (w : Fin n → A) :
    left (k:=k) n c (term a w b) = term (c*a) w b := by
  change (LinearMap.mul k A c).rTensor _ _ = _
  rw [term,outer,LinearMap.rTensor_tmul]
  rfl

theorem right_term (a c b : A) (w : Fin n → A) :
    right (k:=k) n c (term a w b) = term a w (b*c) := by
  rw [right,term,outer,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
  rfl

theorem left_one (z : Outer k A n) : left n 1 z = z := by
  suffices e : left (k:=k) (A:=A) n 1 = LinearMap.id from LinearMap.congr_fun e z
  exact term_ext fun a w b => by rw [left_term,one_mul,LinearMap.id_apply]

theorem left_mul (c a : A) (z : Outer k A n) :
    left n c (left n a z) = left n (c*a) z := by
  suffices e : (left (k:=k) n c).comp (left n a) = left n (c*a) from LinearMap.congr_fun e z
  exact term_ext fun x w b => by rw [LinearMap.comp_apply,left_term,left_term,left_term,mul_assoc]

theorem left_attach (a c : A) (z : B k A n) :
    left n c (attach n a z) = attach n (c*a) z := by
  cases n with
  | zero => rw [attach_zero,left_term,attach_zero]
  | succ n =>
    suffices e : (left (k:=k) (n+1) c).comp (attach (n+1) a) = attach (n+1) (c*a) from
      LinearMap.congr_fun e z
    exact term_ext fun x w b => by erw [LinearMap.comp_apply,attach_term]

theorem left_right (c b : A) (z : Outer k A n) :
    left n c (right n b z) = right n b (left n c z) := by
  suffices e : (left (k:=k) n c).comp (right n b) = (right n b).comp (left n c) from
    LinearMap.congr_fun e z
  exact term_ext fun x w y => by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,left_term,right_term,left_term,right_term]

#print axioms left_attach
#print axioms left_right
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
