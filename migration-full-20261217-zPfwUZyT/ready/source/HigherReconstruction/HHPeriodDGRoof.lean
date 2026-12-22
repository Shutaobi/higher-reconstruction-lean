import HigherReconstruction.HHPeriodDGMap
import HigherReconstruction.HHPeriodCancel

/-!
# Dg representatives and quasi-equivalence spans

A representative of a map on H* has an invertible left leg only. The
right leg is a strict dg functor, and its action on cohomology agrees up
to a natural isomorphism. In particular the target quasi-equivalence
proved by the localization argument will not be an input.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable {U : Type w} {D : Cat.{u} U} [Enriched k D]
  {f : O → U} {F : Functor C D f} {B : DG k C} {B' : DG k D}

namespace DG

structure Span (B : DG k C) (B' : DG k D) where
  M : Type v
  S : Cat.{u} M
  [enr : Enriched k S]
  middle : DG k S
  leftObj : M → O
  rightObj : M → U
  left : Functor S C leftObj
  right : Functor S D rightObj
  p : Strict middle B left
  t : Strict middle B' right
  left_qi : p.Quasi
  right_qi : t.Quasi

attribute [instance] Span.enr

structure Roof (B : DG k C) (B' : DG k D) (F : Functor C D f) where
  M : Type v
  S : Cat.{u} M
  [enr : Enriched k S]
  middle : DG k S
  leftObj : M → O
  rightObj : M → U
  left : Functor S C leftObj
  right : Functor S D rightObj
  p : Strict middle B left
  t : Strict middle B' right
  left_qi : p.Quasi
  agree : Natural (left.follow F) right

attribute [instance] Roof.enr

namespace Roof
variable (r : Roof B B' F)

theorem left_equiv : r.left.Equivalence := r.p.quasi_iff.mp r.left_qi

include r in
theorem linear : F.KLinear k :=
  r.left_equiv.linear_cancel r.p.linear (r.agree.symm.linear r.t.linear)

theorem quasi_iff : r.t.Quasi ↔ F.Equivalence := by
  rw [r.t.quasi_iff]
  exact ⟨fun h => r.left_equiv.cancel (r.agree.symm.equivalence h),
    fun h => r.agree.equivalence (r.left_equiv.follow h)⟩

def span (h : F.Equivalence) : Span B B' where
  M := r.M
  S := r.S
  middle := r.middle
  leftObj := r.leftObj
  rightObj := r.rightObj
  left := r.left
  right := r.right
  p := r.p
  t := r.t
  left_qi := r.left_qi
  right_qi := r.quasi_iff.mpr h

end Roof

namespace Span
variable (x : Span B B')

def finite : Span (B.full (C.FiniteEnd k)) (B'.full (D.FiniteEnd k)) :=
  let l := x.p.quasi_iff.mp x.left_qi
  let r := x.t.quasi_iff.mp x.right_qi
  let a := l.1.finite_iff x.p.linear
  let b := r.1.finite_iff x.t.linear
  { M := Subtype (x.S.FiniteEnd k)
    S := x.S.full (x.S.FiniteEnd k)
    middle := x.middle.full (x.S.FiniteEnd k)
    leftObj := Functor.restrictedObj x.leftObj a
    rightObj := Functor.restrictedObj x.rightObj b
    left := x.left.restrict a
    right := x.right.restrict b
    p := x.p.restrict a
    t := x.t.restrict b
    left_qi := (x.p.restrict a).quasi_iff.mpr (l.restrict_finite x.p.linear)
    right_qi := (x.t.restrict b).quasi_iff.mpr (r.restrict_finite x.t.linear) }

end Span
end DG
end Cat

end HigherReconstruction.Periodic
