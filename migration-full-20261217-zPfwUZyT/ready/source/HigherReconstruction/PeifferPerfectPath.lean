import HigherReconstruction.HHPeriodDetermination

/-! # From a strict dga zigzag to enhanced perfect models

External theorem boundary: choose the enhancement of perfect right
modules for each dga. A single strict quasi-isomorphism gives scalar
extension, a strict dg quasi-equivalence on these models. The two
universal properties are independent of the chosen arrows.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HHPrimitive.COS
universe u v
variable {k : Type u} [Field k]


structure Perfect (k : Type u) [Field k] where
  perf : AlgebraDG k → World.{u,v} k
  model : ∀ B, DG.Model (perf B).B
  extension : ∀ {B E}, Edge B E →
    ∃ (f : (perf B).O → (perf E).O) (F : Functor (perf B).G (perf E).G f)
      (s : DG.Strict (perf B).B (perf E).B F), s.Quasi
  universal : ∀ B E, (model B).Universal (model E)

namespace Perfect
variable (K : Perfect.{u,v} k) {R S : AlgebraDG k}

theorem edge (e : Edge R S) :
    ∃ p : Path (K.perf R) (K.perf S), p.Models (K.model R) (K.model S) := by
  obtain ⟨f,F,s,h⟩ := K.extension e
  exact ⟨Path.forward (g:=f) (J:=F) s h,K.universal R S⟩

theorem along (p : Zigzag R S) :
    ∃ q : Path (K.perf R) (K.perf S), q.Models (K.model R) (K.model S) := by
  induction p with
  | nil => exact ⟨Path.refl _,K.universal _ _⟩
  | fwd p e ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := K.edge e
    exact ⟨r.comp s, K.model _,hr,hs⟩
  | bwd p e ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := K.edge e
    exact ⟨r.comp s.symm,K.model _,hr,hs⟩

variable {O O' : Type v} {C : Cat.{u} O} {C' : Cat.{u} O'}
  [Enriched k C] [Enriched k C'] {A : DG k C} {A' : DG k C'}
  {a : DG.Model A} {a' : DG.Model A'} {Q : O} {Q' : O'}

/-- Single-side enhanced derived Morita theorem for a generator, with
the standard quotient and split-extension universality on its path.
This does not postulate any comparison of the two source categories. -/
def Keller (a : DG.Model A) (Q : O) : Prop :=
  C.Generator Q → ∃ p : Path A.world (K.perf (A.endDG Q)),
    p.Models a (K.model (A.endDG Q))

theorem identify (ke : K.Keller a Q) (gen : C.Generator Q) (r : Zigzag R (A.endDG Q)) :
    ∃ p : Path A.world (K.perf R), p.Models a (K.model R) := by
  obtain ⟨e,h⟩ := ke gen
  obtain ⟨s,hs⟩ := K.along r
  exact ⟨e.comp s.symm,K.model _,h,hs⟩

theorem between (ke : K.Keller a Q) (ke' : K.Keller a' Q')
    (gen : C.Generator Q) (gen' : C'.Generator Q')
    (r : Zigzag R (A.endDG Q)) (s : Zigzag S (A'.endDG Q')) (w : Zigzag R S) :
    ∃ p : Path A.world A'.world, p.Models a a' := by
  obtain ⟨x,hx⟩ := K.identify ke gen r
  obtain ⟨y,hy⟩ := K.identify ke' gen' s
  obtain ⟨z,hz⟩ := K.along w
  exact ⟨x.comp (z.comp y.symm),K.model R,hx,K.model S,hz,hy⟩

#print axioms along
#print axioms between
end Perfect
end HigherReconstruction.Periodic.Cat

