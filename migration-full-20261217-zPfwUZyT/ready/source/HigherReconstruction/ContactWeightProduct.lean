import HigherReconstruction.DiagonalTowerComplex
import Mathlib.LinearAlgebra.Pi

/-! Coordinatewise exactness at every actual weight cut and
completeness of weight products. This supplies the linear step of the
filtered Goldman--Millson application, conditional on the actual
componentwise HKR quasi-isomorphism, not conditional on an exactness
assertion about products. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.WeightProduct
open HigherReconstruction.DiagonalTower
universe u v w
variable {k : Type u} [Field k] {J : Type w}

def product (C : J → Cochain.{u,v} k) : Cochain.{u,max v w} k where
  X n := ∀ j, (C j).X n
  d n :=
    { toFun := fun x j => (C j).d n (x j)
      map_add' := fun x y => funext (fun j => map_add ((C j).d n) (x j) (y j))
      map_smul' := fun c x => funext (fun j => map_smul ((C j).d n) c (x j)) }
  dd n x := funext fun j => (C j).dd n (x j)

def productMap {C D : J → Cochain.{u,v} k} (f : ∀ j, Chain (C j) (D j)) :
    Chain (product C) (product D) where
  app n :=
    { toFun := fun x j => (f j).app n (x j)
      map_add' := fun x y => funext fun j => map_add ((f j).app n) (x j) (y j)
      map_smul' := fun c x => funext fun j => map_smul ((f j).app n) c (x j) }
  comm n x := funext fun j => (f j).comm n (x j)

theorem product_quasi {C D : J → Cochain.{u,v} k} (f : ∀ j, Chain (C j) (D j))
    (h : ∀ j, Quasi (f j)) : Quasi (productMap f) := by
  constructor
  · intro n y hy
    choose x hx w hw using fun j => (h j).lift n (y j) (congrFun hy j)
    exact ⟨x,funext hx,w,funext hw⟩
  · rintro n x hx ⟨w,hw⟩
    choose a ha using fun j =>
      (h j).detect n (x j) (congrFun hx j) ⟨w j,congrFun hw j⟩
    exact ⟨a,funext ha⟩

theorem every_tail_quasi {C D : ℕ → Cochain.{u,v} k} (f : ∀ j, Chain (C j) (D j))
    (h : ∀ j, Quasi (f j)) (s : ℕ) :
    Quasi (productMap (k:=k) (J:={j : ℕ // s ≤ j})
      (C:=fun j => C j.val) (D:=fun j => D j.val) (fun j => f j.val)) :=
  product_quasi _ (fun j => h j.val)

variable {V : ℕ → Type v}

def Compatible (a : ∀ m (j : Fin m), V j.val) : Prop :=
  ∀ (m n : ℕ) (hmn : m ≤ n) (j : Fin m),
    a n ⟨j.val,lt_of_lt_of_le j.isLt hmn⟩ = a m j

def restrict (x : ∀ j, V j) (m : ℕ) (j : Fin m) : V j.val := x j.val

def reconstruct (a : ∀ m (j : Fin m), V j.val) (j : ℕ) : V j :=
  a (j+1) ⟨j,Nat.lt_succ_self j⟩

theorem compatible_restrict (x : ∀ j, V j) : Compatible (restrict x) := by
  intro m n h j
  rfl

theorem reconstruct_restrict (x : ∀ j, V j) :
    reconstruct (restrict x) = x := rfl

theorem restrict_reconstruct (a : ∀ m (j : Fin m), V j.val) (h : Compatible a) :
    restrict (reconstruct a) = a := by
  funext m j
  exact (h (j.val+1) m j.isLt ⟨j.val,Nat.lt_succ_self _⟩).symm

def complete : (∀ j, V j) ≃ {a : (∀ m (j : Fin m), V j.val) // Compatible a} where
  toFun x := ⟨restrict x,compatible_restrict x⟩
  invFun a := reconstruct a.1
  left_inv := reconstruct_restrict
  right_inv a := Subtype.ext (restrict_reconstruct a.1 a.2)

#print axioms product_quasi
#print axioms every_tail_quasi
#print axioms complete
end HigherReconstruction.ContactFormal.WeightProduct
