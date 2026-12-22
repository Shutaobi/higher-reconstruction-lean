import HigherReconstruction.OddRoofConvolution
import HigherReconstruction.OddRoofTwistedSlot

/-! Twisted-unit calculus. The hypotheses below concern a single unit, its
two-sided inverse, and their graded transport across an arbitrary letter.
They are not assertions about cochains, homotopies, or quasi-isomorphisms. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Twist
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
  HigherReconstruction.Characteristic HigherReconstruction.Characteristic.DiagonalBar
open scoped TensorProduct
variable {k A : Type*} [Field k] {g e : A → ℤ} {p : ℤ}
set_option maxHeartbeats 800000

variable {D : RawDG k g}

theorem unsigned_twice (e : A → ℤ) (x : L k A) : push id e (push id e x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b h j => rw [map_add,map_add,h,j]
  | single a c => rw [push_single,push_single,id_eq,id_eq,mul_assoc,sign_square,mul_one]

theorem theta_sign (g e : A → ℤ) (p : ℤ) (x : L k A) :
    θ g p (push id e x) = push id e (θ g p x) := by
  induction x using letter_ind with
  | zero => simp
  | add a b h j => rw [map_add,map_add,h,j,map_add,map_add]
  | smul r i h => rw [map_smul,map_smul,h,map_smul,map_smul]
  | basis i =>
    have a : push (k:=k) id e (letter₀ k i) = koszulSign k (e i) • letter₀ k i := by
      rw [letter₀,push_single,Finsupp.smul_single,smul_eq_mul,one_mul,mul_one]
      rfl
    rw [a,map_smul,theta_grade _ (atom_grade g i),map_smul,a,smul_comm]

theorem conv_put (D : RawDG k g) (e : A → ℤ) (x : L k A) (f h : Fn k A) (v : V k A) :
    conv D f h (put e 1 x v) =
      conv D (f.comp (put e 1 x)) h v +
      conv D (f.comp (signOp e 1)) (h.comp (put e 1 x)) v := by
  have b := (put_relative e 1 x).apply v
  simp only [conv,LinearMap.comp_apply,b,map_add]
  rw [← LinearMap.comp_apply (TensorProduct.map f h) (TensorProduct.map _ LinearMap.id),
    ← TensorProduct.map_comp,LinearMap.comp_id,
    ← LinearMap.comp_apply (TensorProduct.map f h) (TensorProduct.map (signOp e 1) _),
    ← TensorProduct.map_comp]

theorem move_out (D : RawDG k g) (a b f t : Fn k A) (c : Module.End k (L k A))
    (h : ∀ x y, D.mul (a x) (b y) = c (D.mul (f x) (t y))) (v : V k A) :
    conv D a b v = c (conv D f t v) := by
  have j : (TensorProduct.lift D.mul).comp (TensorProduct.map a b) =
      c.comp ((TensorProduct.lift D.mul).comp (TensorProduct.map f t)) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul,h]
  rw [conv,← LinearMap.comp_assoc,j,conv]
  rfl

structure UnitTwist (D : RawDG k g) (e : A → ℤ) where
  q : L k A
  inverse : L k A
  zero : D.d = 0
  degree : Grade g 0 q
  invDegree : Grade g (-2) inverse
  fixed : rel id e 0 D.m D.m
  cross : ∀ a, D.mul q a = D.mul (θ g 1 (push id e a)) q
  cancel₁ : ∀ a, D.mul inverse (D.mul q a) = a
  cancel₂ : ∀ a, D.mul q (D.mul inverse a) = a

namespace UnitTwist
variable (U : UnitTwist D e)

abbrev T : EndV k A := put e 1 U.q
abbrev R : Module.End k (L k A) := D.mul U.inverse

theorem theta_q (p : ℤ) : θ g p U.q = koszulSign k p • U.q := by
  rw [theta_grade p U.degree,zero_add,mul_one]

theorem theta_R (x : L k A) : θ g 1 (U.R x) = -(U.R (θ g 1 x)) := by
  rw [R,theta_mul D,theta_grade _ U.invDegree,show (1:ℤ)*(-2+1) = -1 by norm_num,
    sign_neg_one,neg_one_smul,map_neg,LinearMap.neg_apply]

theorem turn (x : L k A) : U.R (D.mul (θ g 1 x) U.q) = push id e x := by
  have h := U.cross (push id e x)
  rw [unsigned_twice] at h
  rw [← h]
  exact U.cancel₁ _

theorem cross_right (p : ℤ) (x y : L k A) :
    D.mul (θ g p x) (U.R y) = U.R (D.mul (θ g (p+1) (push id e x)) y) := by
  have h : Function.Injective (D.mul U.q) :=
    Function.LeftInverse.injective (g:=U.R) U.cancel₁
  apply h
  rw [← D.assoc,U.cross,← theta_sign g e p x,← theta_add,add_comm 1 p,D.assoc,R,U.cancel₂,U.cancel₂]

theorem project_slot (v : V k A) : D.project (U.T v) = 0 := by
  rw [project_formula,U.zero,LinearMap.zero_apply,neg_zero,zero_sub,T,conv_put,
    LinearMap.comp_assoc,put_empty,empty_map,conv_empty_left,conv_empty_right,
    LinearMap.comp_assoc,sign_core,LinearMap.comp_apply,LinearMap.comp_apply,
    U.theta_q,sign_one,neg_one_smul,map_neg,LinearMap.neg_apply,neg_eq_zero,neg_add_eq_zero]
  exact U.cross _

theorem commutes : D.b.comp U.T = U.T.comp D.b :=
  put_detect U.fixed U.degree U.project_slot

theorem scalar_slot (p : ℤ) (x : L k A) :
    koszulSign k p • U.R (D.mul (θ g (p+1) U.q) x) = -x := by
  rw [U.theta_q,map_smul,LinearMap.smul_apply,map_smul,R,U.cancel₁,← neg_sign,neg_smul,
    smul_neg,sign_smul_involutive]

theorem right_cut (p : ℤ) (f : Fn k A) (v : V k A) :
    conv D ((θ g p).comp corestrict) (U.R.comp (f.comp U.T)) v =
      U.R (conv D (((θ g (p+1)).comp corestrict).comp (signOp e 1)) (f.comp U.T) v) := by
  apply move_out
  intro x y
  rw [LinearMap.comp_assoc,sign_core]
  exact U.cross_right _ _ _

theorem left_cut (f : Fn k A) (v : V k A) :
    conv D ((θ g 1).comp (U.R.comp (f.comp U.T))) corestrict v =
      -(U.R (conv D ((θ g 1).comp (f.comp U.T)) corestrict v)) := by
  change _ = (-U.R) _
  apply move_out
  intro x y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,U.theta_R,map_neg,LinearMap.neg_apply,
    LinearMap.neg_apply,LinearMap.comp_apply,R,D.assoc]
  rfl

#print axioms turn
#print axioms cross_right
#print axioms project_slot
#print axioms commutes
#print axioms scalar_slot
#print axioms right_cut
#print axioms left_cut
end UnitTwist
end HigherReconstruction.OddRoof.Taylor.Twist
