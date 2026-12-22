import HigherReconstruction.HHPeriodChange
import HigherReconstruction.HHPeriodExtendEquiv
import HigherReconstruction.HHPeriodRoute

/-!
# Descending one oriented strict quasi-equivalence

A model packages the ordinary constructions at a single vertex. Its
data do not mention an equivalence or any neighbouring vertex. The two
existence clauses for extending arbitrary dg functors are target-specific.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
namespace DG
variable {O U : Type v} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U} {F : Functor C D f}
  {k : Type u} [Field k] [Enriched k C] [Enriched k D] {A : DG k C} {B : DG k D}

structure Model (A : DG k C) where
  cones : C.Cones
  fill : C.Fill
  V : Cat.{u} O
  [lin : Enriched k V]
  W : DG k V
  q : Functor C V id
  quotient : Quotient A W q C.Intrinsic
  fractions : CommonRefinement q C.Intrinsic
  Z : World.{u,v} k
  j : O → Z.O
  ι : Functor V Z.G j
  closure : SplitClosure W Z.B ι

attribute [instance] Model.lin

namespace Model
variable (a : Model A) (b : Model B)

def Universal : Prop :=
  Descends A a.W a.q C.Intrinsic b.W ∧ ExtendsTo a.W a.Z.B a.ι b.Z.B

theorem descend (u : a.Universal b) (t : Strict A B F) (e : t.Quasi) :
    ∃ (J : Functor a.V b.V f), Factors a.q (F.follow b.q) J ∧ J.Equivalence ∧
      Nonempty (Roof a.W b.W J) := by
  have h := t.quasi_iff.mp e
  have z : ∀ X, C.Intrinsic X → b.V.IsZero ((id ∘ f) X) :=
    fun X p => b.quotient.kill _ ((h.intrinsic_iff X).mp p)
  obtain ⟨J,s,p⟩ := u.1 (t.follow b.quotient.arrow).roof z
  exact ⟨J,s,h.quotient a.quotient.roofs b.fractions a.cones b.cones b.fill s
    b.quotient.roofs,p⟩

theorem step (u : a.Universal b) (t : Strict A B F) (e : t.Quasi) :
    Nonempty (Span a.Z.B b.Z.B) := by
  obtain ⟨J,_,eq,⟨r⟩⟩ := a.descend b u t e
  obtain ⟨_,_,⟨ext⟩,⟨s⟩⟩ := u.2 b.closure.closure.complete (r.follow b.closure.arrow)
  exact ⟨s.span (ext.completion_equiv a.closure.closure b.closure.closure eq)⟩

end Model
end DG
end Cat

end HigherReconstruction.Periodic
