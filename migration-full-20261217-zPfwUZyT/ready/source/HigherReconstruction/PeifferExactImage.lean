import HigherReconstruction.PeifferThickSum
import HigherReconstruction.PeifferCornerProjective

/-! # The exact functor taking finite modules to the singularity category
No generation or preservation of finite sums in thick closure is assumed.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open Periodic
universe u v
variable {T : Type u} [CommRing T] {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O}

structure ExactImage (T : Type u) [CommRing T] (D : Cat.{u} O)
    (Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O) where
  map {X Y : Type u} [AddCommGroup X] [Module T X] [Module.Finite T X]
    [AddCommGroup Y] [Module T Y] [Module.Finite T Y] :
    (X →ₗ[T] Y) →+ D.Hom (Γ X) (Γ Y)
  grade {X Y : Type u} [AddCommGroup X] [Module T X] [Module.Finite T X]
    [AddCommGroup Y] [Module T Y] [Module.Finite T Y] (f : X →ₗ[T] Y) :
    map f ∈ D.W (Γ X) (Γ Y) 0
  identity (X : Type u) [AddCommGroup X] [Module T X] [Module.Finite T X] :
    map (LinearMap.id : X →ₗ[T] X) = D.one (Γ X)
  comp {X Y Z : Type u} [AddCommGroup X] [Module T X] [Module.Finite T X]
    [AddCommGroup Y] [Module T Y] [Module.Finite T Y]
    [AddCommGroup Z] [Module T Z] [Module.Finite T Z]
    (f : X →ₗ[T] Y) (g : Y →ₗ[T] Z) : D.mul (map f) (map g) = map (g.comp f)
  seq {X Y Z : Type u} [AddCommGroup X] [Module T X] [Module.Finite T X]
    [AddCommGroup Y] [Module T Y] [Module.Finite T Y]
    [AddCommGroup Z] [Module T Z] [Module.Finite T Z]
    (i : X →ₗ[T] Y) (p : Y →ₗ[T] Z) :
    Function.Injective i → Function.Surjective p → (∀ y, p y = 0 ↔ ∃ x, i x = y) →
    ∃ c : D.Hom (Γ Z) (Γ X), D.Triangle (map i) (map p) c

namespace ExactImage
variable (F : ExactImage T D Γ) {X Y : Type u}
  [AddCommGroup X] [Module T X] [Module.Finite T X]
  [AddCommGroup Y] [Module T Y] [Module.Finite T Y]
  {P : O → Prop} (th : D.Thick P) (sh : D.Shifts) (co : D.Cones)

include F th in
theorem retract (i : X →ₗ[T] Y) (p : Y →ₗ[T] X) (e : p.comp i = LinearMap.id)
    (hy : P (Γ Y)) : P (Γ X) := by
  refine th.split (F.grade i) (by simpa using F.grade p) ?_ hy
  rw [F.comp,e,F.identity]

include F th sh co in
theorem powers (hx : P (Γ X)) (n : ℕ) : P (Γ (Fin n → X)) := by
  induction n with
  | zero =>
    refine F.retract th 0 0 ?_ hx
    exact LinearMap.ext fun _ => funext fun j => Fin.elim0 j
  | succ n ih =>
    let a : (Fin (n+1) → X) →ₗ[T] X := LinearMap.proj 0
    let b : (Fin (n+1) → X) →ₗ[T] (Fin n → X) := LinearMap.pi fun j => LinearMap.proj j.succ
    let i : X →ₗ[T] (Fin (n+1) → X) := LinearMap.pi (Fin.cases LinearMap.id fun _ => 0)
    let j : (Fin n → X) →ₗ[T] (Fin (n+1) → X) :=
      LinearMap.pi (Fin.cases 0 fun z => LinearMap.proj z)
    have sum : i.comp a + j.comp b = LinearMap.id := by
      apply LinearMap.ext
      intro f
      funext z
      cases z using Fin.cases with
      | zero => exact add_zero (f 0)
      | succ l => exact zero_add (f l.succ)
    refine th.two sh co hx ih (F.grade a) (F.grade i) (F.grade b) (F.grade j) ?_
    rw [F.comp,F.comp,← map_add,sum,F.identity]

#print axioms powers
end ExactImage
end HigherReconstruction.FiniteQuotient

