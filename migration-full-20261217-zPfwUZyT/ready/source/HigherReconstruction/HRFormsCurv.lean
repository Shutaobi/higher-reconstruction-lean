import HigherReconstruction.HRFormsOps

/-! Curvature of a total degree-zero input. All sums are finite at
the exterior degree in question. No dimension-dependent bound on
polynomial degree is used. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {n l m : ℕ}
variable (A : Ops k)
set_option maxHeartbeats 650000

def horizontal (x : A.Zero n) (f : ℕ) : A.One n f :=
  A.unary.horizontal (-(f:ℤ)) (Forms k n) (A.read x f)

def vertical (x : A.Zero n) : (f : ℕ) → A.One n f
  | 0 => 0
  | a+1 => A.move (show -(a:ℤ)+1 = -((a+1:ℕ):ℤ)+1+1 by omega)
      (A.unary.verticalPart (-(a:ℤ)) n (A.read x a))

def term (x : A.Zero n) (f : ℕ) (i : Fin (f+1)) : A.One n f :=
  A.move (show (-(i.val:ℤ)+1)+(-((f-i.val:ℕ):ℤ)+1) = -(f:ℤ)+1+1 by omega)
    ((A.pair (-(i.val:ℤ)) (-((f-i.val:ℕ):ℤ))).value
      (-((f-i.val:ℕ):ℤ)) i.val (f-i.val:ℕ) (x i.val) (x (f-i.val)))

def curv (x : A.Zero n) (f : ℕ) : A.One n f :=
  A.horizontal x f + A.vertical x f + (2:k)⁻¹ • ∑ i : Fin (f+1), A.term x f i

theorem horizontal_pull (u : Fin (l+1) → Fin (n+1)) (x : A.Zero n) (f : ℕ) :
    A.base u (-(f:ℤ)+1+1) (A.horizontal x f) = A.horizontal (A.restrict u x) f := by
  rw [horizontal,horizontal,← read_base]
  exact (A.unary.horizontal_post (-(f:ℤ)) (pull k u).toLinearMap (A.read x f)).symm

theorem vertical_pull (u : Fin (l+1) → Fin (n+1)) (x : A.Zero n) (f : ℕ) :
    A.base u (-(f:ℤ)+1+1) (A.vertical x f) = A.vertical (A.restrict u x) f := by
  cases f with
  | zero => rw [vertical,vertical,map_zero]
  | succ a =>
    rw [vertical,vertical,move_base,← read_base]
    exact congrArg (A.move (show -(a:ℤ)+1 = -((a+1:ℕ):ℤ)+1+1 by omega))
      (A.unary.vertical_pull (-(a:ℤ)) u (A.read x a))

theorem term_pull (u : Fin (l+1) → Fin (n+1)) (x : A.Zero n) (f : ℕ) (i : Fin (f+1)) :
    A.base u (-(f:ℤ)+1+1) (A.term x f i) = A.term (A.restrict u x) f i := by
  rw [term,term,move_base]
  exact congrArg (A.move (show (-(i.val:ℤ)+1)+(-((f-i.val:ℕ):ℤ)+1) = -(f:ℤ)+1+1 by omega))
    ((A.pair (-(i.val:ℤ)) (-((f-i.val:ℕ):ℤ))).value_pull
      (-((f-i.val:ℕ):ℤ)) i.val (f-i.val:ℕ) u (x i.val) (x (f-i.val)))

theorem curv_pull (u : Fin (l+1) → Fin (n+1)) (x : A.Zero n) (f : ℕ) :
    A.base u (-(f:ℤ)+1+1) (A.curv x f) = A.curv (A.restrict u x) f := by
  simp only [curv,map_add,map_smul,map_sum,horizontal_pull,vertical_pull,term_pull]

def MC (x : A.Zero n) : Prop := ∀ f, A.curv x f = 0

theorem mc_pull (u : Fin (l+1) → Fin (n+1)) {x : A.Zero n} (hx : A.MC x) :
    A.MC (A.restrict u x) := by
  intro f
  rw [← curv_pull,hx f,map_zero]

#print axioms horizontal_pull
#print axioms vertical_pull
#print axioms term_pull
#print axioms curv_pull
#print axioms mc_pull
end HigherReconstruction.HRForms.Ops
end
