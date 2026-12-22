import HigherReconstruction.HHPeriodCommon
import HigherReconstruction.HHPeriodApply

/-!
# Paired Booth comparisons

The comparison theorem is applied separately on both sides. The maps do
not need to commute with the given perfect equivalence on free objects,
to preserve a period, or to be quasi-isomorphisms in positive degrees.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide

variable {k : Type u} [Field k] {A L : AlgebraDG k}

open Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Cat.Functor C V id} {F : Cat.Functor C D f} {G : Cat.Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Cat.Functor V K j}
  {g : I → U} {H : Cat.Functor K D g}
universe v' w'
variable {O' : Type v'} {U' : Type w'} {C' : Cat.{u} O'} {D' : Cat.{u} U'}
  {m : O → O'} {E : Cat.Functor C C' m} {f' : O' → U'} {F' : Cat.Functor C' D' f'} {Q' : O'}

variable {A' L' : AlgebraDG k}

theorem Booth.common (b : Booth A L) (b' : Booth A' L')
    (p : Scalars (A:=A) (L:=L) b.xi Q F)
    (p' : Scalars (A:=A') (L:=L') b'.xi Q' F')
    (u : PeriodUnit L (-2)) (u' : PeriodUnit L' (-2))
    (e : E.Equivalence) (cones : C.Cones) (sh : C.Shifts) (tr : C'.Fill)
    (v : RoofCalculus q C.Intrinsic) (r : Completion ι)
    (d : Descent q C.Intrinsic D) (d' : Descent q C.Intrinsic D')
    (l : Extension ι D) (l' : Extension ι D')
    (complete : D.Complete) (complete' : D'.Complete) (fill : D.Fill) (fill' : D'.Fill) :
    (∀ X, C.Bounded Q X ↔ C'.Bounded Q' (m X)) ∧
    (∀ X, D.IsZero (f X) ↔ D'.IsZero (f' (m X))) ∧
    Nonempty (Recovery q ι F) ∧ Nonempty (Recovery q ι (E.follow F')) :=
  (b.tail p u).common (b'.tail p' u') e cones sh tr v r d d' l l'
    complete complete' fill fill'


end HigherReconstruction.Periodic
