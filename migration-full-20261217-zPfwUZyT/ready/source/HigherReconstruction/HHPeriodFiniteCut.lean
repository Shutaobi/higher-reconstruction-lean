import HigherReconstruction.HHPeriodSubcategory

/-!
# §4.2: finite-End restriction of both recoveries

Both restricted functors have exactly the same source: the full
subcategory on objects with finite-dimensional endomorphisms in degree
zero in the completed intrinsic quotient.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Functor V K j}
  {g : I → U} {H : Functor K D g}
universe v' w'
variable {O' : Type v'} {U' : Type w'} {C' : Cat.{u} O'} {D' : Cat.{u} U'}
  {m : O → O'} {E : Functor C C' m} {f' : O' → U'} {F' : Functor C' D' f'} {Q' : O'}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k D]

variable [Enriched k V] [Enriched k K] [Enriched k C'] [Enriched k D']

structure Cut (k : Type u) [Field k] {I : Type z} {U : Type w}
    (K : Cat.{u} I) (D : Cat.{u} U) [Enriched k K] [Enriched k D] where
  obj : Subtype (K.FiniteEnd k) → Subtype (D.FiniteEnd k)
  functor : Functor (K.full (K.FiniteEnd k)) (D.full (D.FiniteEnd k)) obj
  linear : functor.KLinear k
  equiv : functor.Equivalence

def Recovery.cut (x : Recovery q ι F)
    (a : F.KLinear k) (b : q.KLinear k) (c : ι.KLinear k) (r : Completion ι) :
    Cut k K D :=
  let h : x.completed.KLinear k := (x.linear a b c r).2
  let e := x.equiv.1.finite_iff h
  ⟨Functor.restrictedObj x.obj e,x.completed.restrict e,
    Functor.KLinear.restrict h e,x.equiv.restrict_finite h⟩

theorem Functor.Tail.finite_cut (h : F.Tail Q) (h' : F'.Tail Q') (e : E.Equivalence)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : RoofCalculus q C.Intrinsic) (r : Completion ι)
    (d : Descent q C.Intrinsic D) (d' : Descent q C.Intrinsic D')
    (l : Extension ι D) (l' : Extension ι D')
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill)
    (a : F.KLinear k) (a' : F'.KLinear k) (t : E.KLinear k)
    (b : q.KLinear k) (c : ι.KLinear k) :
    Nonempty (Cut k K D) ∧ Nonempty (Cut k K D') := by
  obtain ⟨_,_,⟨x⟩,⟨y⟩⟩ := h.common h' e cones sh tr v r d d' l l' complete complete' fill fill'
  exact ⟨⟨x.cut a b c r⟩,⟨y.cut (t.follow a') b c r⟩⟩

end Cat

end HigherReconstruction.Periodic
