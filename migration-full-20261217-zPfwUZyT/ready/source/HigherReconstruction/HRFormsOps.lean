import HigherReconstruction.HRFormsPair
import HigherReconstruction.HRFormsChain
import HigherReconstruction.HRFormsSimplicial

/-! Simultaneous grading of the very same complete window tower.
D uses unshifted degrees. The degree of the shifted bracket is +1,
with the sign in B itself as in Shift.binary. The variables below ask
only for the unary and binary maps at finite levels, no MC law. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {n l m : ℕ}
set_option maxHeartbeats 540000

structure Ops (k : Type) [Field k] where
  D : ℤ → Tower k
  δ : ∀ p m, (D (p+1)).G m →ₗ[k] (D (p+1+1)).G m
  lowerD : ∀ p {i j} (h : i≤j) x,
    (D (p+1+1)).down i j h (δ p j x) = δ p i ((D (p+1)).down i j h x)
  square : ∀ p m x, δ (p+1) m (δ p m x) = 0
  B : ∀ p q m, (D (p+1)).G m →ₗ[k] (D (q+1)).G m →ₗ[k] (D ((p+1)+(q+1))).G m
  lowerB : ∀ p q {i j} (h : i≤j) x y,
    (D ((p+1)+(q+1))).down i j h (B p q j x y) =
      B p q i ((D (p+1)).down i j h x) ((D (q+1)).down i j h y)

namespace Ops
variable (A : Ops k)

def unary : Chain k where
  G p := A.D (p+1)
  δ := A.δ
  lower := A.lowerD
  square := A.square

def pair (p q : ℤ) : Pair k where
  left := A.D (p+1)
  right := A.D (q+1)
  out := A.D ((p+1)+(q+1))
  raw := A.B p q
  lower := A.lowerB p q

abbrev Gr (d : ℤ) (n : ℕ) := (A.D d).Limit (Forms k n)
abbrev Zero (n : ℕ) := ∀ a : ℕ, (A.D (-(a:ℤ)+1)).Limit (piece k n a)
abbrev One (n f : ℕ) := A.Gr (-(f:ℤ)+1+1) n

def read (x : A.Zero n) (a : ℕ) : A.Gr (-(a:ℤ)+1) n :=
  changeForm (U:=↥(piece k n a)) (V:=Forms k n) (A.D (-(a:ℤ)+1)).G (A.D (-(a:ℤ)+1)).down (piece k n a).subtype (x a)

def move {a b : ℤ} (e : a=b) : A.Gr a n →ₗ[k] A.Gr b n := by
  subst b; exact LinearMap.id

def base (θ : Fin (l+1) → Fin (n+1)) (d : ℤ) : A.Gr d n →ₗ[k] A.Gr d l :=
  changeForm (A.D d).G (A.D d).down (pull k θ).toLinearMap

def restrict (θ : Fin (l+1) → Fin (n+1)) (x : A.Zero n) : A.Zero l :=
  fun a => changeForm (U:=↥(piece k n a)) (V:=↥(piece k l a))
    (A.D (-(a:ℤ)+1)).G (A.D (-(a:ℤ)+1)).down (pullPiece k θ a) (x a)

theorem move_base (θ : Fin (l+1) → Fin (n+1)) {a b : ℤ} (e : a=b) (x : A.Gr a n) :
    A.base θ b (A.move e x) = A.move e (A.base θ a x) := by
  subst b; rfl

theorem read_base (θ : Fin (l+1) → Fin (n+1)) (x : A.Zero n) (a : ℕ) :
    A.base θ (-(a:ℤ)+1) (A.read x a) = A.read (A.restrict θ x) a := by
  unfold base read restrict
  rw [changeForm_comp,changeForm_comp]
  rfl

theorem restrict_id (x : A.Zero n) : A.restrict id x = x := by
  funext a
  simp only [restrict,piece_id,changeForm_id]

theorem restrict_comp (u : Fin (l+1) → Fin (m+1)) (v : Fin (m+1) → Fin (n+1))
    (x : A.Zero n) : A.restrict u (A.restrict v x) = A.restrict (v ∘ u) x := by
  funext a
  simp only [restrict,changeForm_comp,piece_comp]

#print axioms unary
#print axioms pair
#print axioms read_base
#print axioms move_base
#print axioms restrict_id
#print axioms restrict_comp
end Ops
end HigherReconstruction.HRForms
end
