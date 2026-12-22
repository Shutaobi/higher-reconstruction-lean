import HigherReconstruction.HHPeriodTransport

/-!
# §4.2: one completed quotient, two recovered targets

The same intrinsic subcategory, quotient functor and completion occur on
both sides. In particular no comparison of the two periodic categories
is an input. We retain the descent square and the extension isomorphism,
rather than returning only a proposition about existence of equivalences.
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

structure Recovery (q : Functor C V id) (ι : Functor V K j) (F : Functor C D f) where
  descended : Functor V D f
  factors : Factors q F descended
  ff : descended.FullyFaithful
  obj : I → U
  completed : Functor K D obj
  extend : Extends ι descended completed
  equiv : completed.Equivalence

namespace Functor.Tail

theorem recover (h : F.Tail Q) (cones : C.Cones) (sh : C.Shifts)
    (v : RoofCalculus q C.Intrinsic) (d : Descent q C.Intrinsic D)
    (r : Completion ι) (l : Extension ι D) (complete : D.Complete) (fill : D.Fill) :
    Nonempty (Recovery q ι F) := by
  obtain ⟨_,_,G,t,ff,g,H,⟨e⟩,eq⟩ := h.completed cones sh v d r l complete fill
  exact ⟨⟨G,t,ff,g,H,e,eq⟩⟩

theorem common (h : F.Tail Q) (h' : F'.Tail Q') (e : E.Equivalence)
    (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : RoofCalculus q C.Intrinsic) (r : Completion ι)
    (d : Descent q C.Intrinsic D) (d' : Descent q C.Intrinsic D')
    (l : Extension ι D) (l' : Extension ι D')
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill) :
    (∀ X, C.Bounded Q X ↔ C'.Bounded Q' (m X)) ∧
    (∀ X, D.IsZero (f X) ↔ D'.IsZero (f' (m X))) ∧
    Nonempty (Recovery q ι F) ∧ Nonempty (Recovery q ι (E.follow F')) := by
  obtain ⟨T,_,hT⟩ := h'.transport e cones tr
  refine ⟨?_,?_,h.recover cones sh v d r l complete fill,
    hT.recover cones sh v d' r l' complete' fill'⟩
  · intro X
    exact (C.bounded_iff h.source X).trans
      ((e.intrinsic_iff X).trans (C'.bounded_iff h'.source (m X)).symm)
  · intro X
    exact (h.intrinsic_kernel X).symm.trans ((e.intrinsic_iff X).trans
      (h'.intrinsic_kernel (m X)))

end Functor.Tail
end Cat

end HigherReconstruction.Periodic
