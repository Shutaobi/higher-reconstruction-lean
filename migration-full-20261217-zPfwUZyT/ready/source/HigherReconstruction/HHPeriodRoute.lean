import HigherReconstruction.HHPeriodDGCompose

/-!
# Composing dg quasi-equivalences without strictifying inverses

The middle objects are arbitrary enhanced categories. A path can be
traversed in either direction, but every single arrow still has an
actual chain map and a proved quasi-equivalence property. We restrict
each arrow, not just the induced equivalence on the homotopy categories.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat

structure World (k : Type u) [Field k] where
  O : Type v
  G : Cat.{u} O
  [enr : Enriched k G]
  B : DG k G

attribute [instance] World.enr

variable {k : Type u} [Field k] {O U : Type v} {C : Cat.{u} O} {D : Cat.{u} U}
  [Enriched k C] [Enriched k D] {f : O → U} {F : Functor C D f} {B : DG k C} {B' : DG k D}

def DG.world (B : DG k C) : World.{u,v} k where
  O := O
  G := C
  B := B

def World.finite (X : World.{u,v} k) : World.{u,v} k :=
  (X.B.full (X.G.FiniteEnd k)).world

inductive Path : World.{u,v} k → World.{u,v} k → Type (max (u+1) (v+1)) where
  | forward {X Y : World.{u,v} k} {g : X.O → Y.O} {J : Functor X.G Y.G g}
      (a : DG.Strict X.B Y.B J) (q : a.Quasi) : Path X Y
  | symm {X Y : World.{u,v} k} (p : Path X Y) : Path Y X
  | comp {X Y Z : World.{u,v} k} (p : Path X Y) (r : Path Y Z) : Path X Z

namespace Path

def step (a : DG.Strict B B' F) (q : a.Quasi) : Path B.world B'.world :=
  .forward (g := f) (J := F) a q

def refl (X : World.{u,v} k) : Path X X :=
  step (DG.Strict.ident X.B) ((DG.Strict.ident X.B).quasi_iff.mpr X.G.ident_equivalence)

def finite {X Y : World.{u,v} k} (p : Path X Y) : Path X.finite Y.finite := by
  induction p with
  | forward a q =>
    have e := a.quasi_iff.mp q
    let d := a.restrict (e.1.finite_iff a.linear)
    exact step d (d.quasi_iff.mpr (e.restrict_finite a.linear))
  | symm _ h => exact h.symm
  | comp _ _ l r => exact l.comp r

end Path

def DG.Span.path (x : DG.Span B B') : Path B.world B'.world :=
  (Path.step x.p x.left_qi).symm.comp (Path.step x.t x.right_qi)

end Cat

end HigherReconstruction.Periodic
