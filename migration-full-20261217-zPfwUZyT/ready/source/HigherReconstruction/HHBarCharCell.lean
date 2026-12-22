import HigherReconstruction.HHBarCharRaw
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Prod

/-!
Actual right dg modules inside ambient rings. The ambient type may
contain extra elements (e.g. all functions of t); the degree n piece
is *only* gr n. All induced maps and actions preserve these pieces.
Extension means a graded-split extension with an arbitrary closed
degree-one off-diagonal entry. A retract in this file is strict.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Envelope
open MulOpposite (op)
universe u
variable {R : Type u} [Ring R] {n m : ℤ}
set_option maxHeartbeats 550000


def sign {X : Type*} [AddCommGroup X] (n : ℤ) (x : X) :=
  if n % 2 = 0 then x else -x

theorem sign_shift {X : Type*} [AddCommGroup X] (n : ℤ) (x : X) :
    -sign (n-1) x = sign n x := by
  unfold sign
  split <;> split <;> first | omega | rfl | exact neg_neg _

structure Base (R : Type u) [Ring R] where
  gr : ℤ → AddSubgroup R
  mul : ∀ {n m : ℤ} {x y}, x ∈ gr n → y ∈ gr m → x*y ∈ gr (n+m)
  one : (1:R) ∈ gr 0
  d : R →+ R
  degree : ∀ {n : ℤ} {x}, x ∈ gr n → d x ∈ gr (n+1)
  sq : ∀ x, d (d x) = 0
  leibniz : ∀ {n : ℤ} {x}, x ∈ gr n → ∀ y, d (x*y) = d x*y + sign n (x*d y)

variable (B : Base R)

structure Cell (B : Base R) where
  X : Type u
  [add : AddCommGroup X]
  [action : Module Rᵐᵒᵖ X]
  gr : ℤ → AddSubgroup X
  mul : ∀ {n m : ℤ} {x y}, x ∈ gr n → y ∈ B.gr m → op y • x ∈ gr (n+m)
  d : X →+ X
  degree : ∀ {n : ℤ} {x}, x ∈ gr n → d x ∈ gr (n+1)
  sq : ∀ x, d (d x) = 0
  leibniz : ∀ {n : ℤ} {x}, x ∈ gr n → ∀ y,
    d (op y • x) = op y • d x + sign n (op (B.d y) • x)

attribute [instance] Cell.add Cell.action

variable {B}
namespace Cell
variable (M N : Cell B)

abbrev shift : Cell B where
  X := M.X
  gr n := M.gr (n-1)
  mul := by
    intro n m x y hx hy
    rw [show n+m-1=n-1+m by omega]
    exact M.mul hx hy
  d := -M.d
  degree := by
    intro n x hx
    rw [show n+1-1=n-1+1 by omega]
    exact AddSubgroup.neg_mem _ (M.degree hx)
  sq := by
    intro x
    simp only [AddMonoidHom.neg_apply,map_neg,M.sq,neg_zero]
  leibniz := by
    intro n x hx y
    simp only [AddMonoidHom.neg_apply,M.leibniz hx,smul_neg,neg_add,sign_shift]

structure Map (M N : Cell B) (q : ℤ) where
  f : M.X →ₗ[Rᵐᵒᵖ] N.X
  grade : ∀ {n : ℤ} {x}, x ∈ M.gr n → f x ∈ N.gr (n+q)
  chain : ∀ x, N.d (f x) = sign q (f (M.d x))

structure Retract (M N : Cell B) where
  i : Map M N 0
  r : Map N M 0
  triangle : ∀ x, r.f (i.f x) = x

abbrev join (j : Map M N 1) : Cell B where
  X := M.X × N.X
  gr n := (M.gr n).prod (N.gr n)
  mul := by
    intro n m x y hx hy
    exact ⟨M.mul hx.1 hy,N.mul hx.2 hy⟩
  d := {
    toFun x := (M.d x.1, j.f x.1 + N.d x.2)
    map_zero' := by simp
    map_add' := by
      rintro ⟨x,y⟩ ⟨x',y'⟩
      simp only [Prod.mk_add_mk,map_add,Prod.mk.injEq]
      exact ⟨trivial,add_add_add_comm _ _ _ _⟩ }
  degree := by
    intro n x hx
    exact ⟨M.degree hx.1,AddSubgroup.add_mem _ (j.grade hx.1) (N.degree hx.2)⟩
  sq := by
    rintro ⟨x,y⟩
    change (M.d (M.d x),j.f (M.d x) + N.d (j.f x + N.d y)) = (0,0)
    rw [M.sq,map_add,N.sq,add_zero,j.chain]
    simp [sign]
  leibniz := by
    rintro n ⟨x,y⟩ ⟨hx,hy⟩ a
    apply Prod.ext
    · change M.d (op a • x) = op a • M.d x + (sign n (op (B.d a) • x,op (B.d a) • y)).1
      rw [M.leibniz hx]
      unfold sign; split <;> rfl
    · change j.f (op a • x) + N.d (op a • y) =
        op a • (j.f x + N.d y) + (sign n (op (B.d a) • x,op (B.d a) • y)).2
      rw [map_smul,N.leibniz hy,smul_add,add_assoc]
      unfold sign; split <;> rfl

inductive Thick (P : Cell B) : Cell B → Prop
  | self : Thick P P
  | shift {X} : Thick P X → Thick P X.shift
  | join {X Y} : Thick P X → Thick P Y → ∀ j : Map X Y 1, Thick P (X.join Y j)
  | retract {X Y} : Thick P Y → Retract X Y → Thick P X

end Cell
#print axioms Cell.shift
#print axioms Cell.join
end HigherReconstruction.Characteristic.Envelope
