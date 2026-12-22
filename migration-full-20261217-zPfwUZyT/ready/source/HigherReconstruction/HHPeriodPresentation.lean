import HigherReconstruction.HHPeriodConjugate
import HigherReconstruction.HHPeriodUnitPath

/-!
# Passing from Booth's dg models to the actual enhanced action

The dg models for Q and L_M need only be related to the relevant Hom
complexes by specified zigzags. The comparison square is the usual
compatibility of the extension on the free object. Its left side is
not assumed to be an isomorphism. We allow the geometric object f Q
to be Λe, isomorphic to M only in the singularity category.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HHPrimitive.COS
variable {O : Type v} {U : Type v} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {F : Functor C D f} {Q : O}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k D]
  {A : DG k C} {L : DG k D}

namespace DG

structure Presentation {R S : AlgebraDG k} (b : Booth R S) (A : DG k C) (L : DG k D)
    (F : Functor C D f) (Q : O) (M : U) where
  generator : C.Generator Q
  arrow : Strict A L F
  iso : D.Iso (f Q) M 0
  source : Zigzag R (A.endDG Q)
  target : Zigzag S (L.endDG M)
  square (i : ℤ) (x : H R i) :
    iso.transport i (F.atDeg Q Q i (A.cohom Q Q i (source.equiv i x))) =
      L.cohom M M i (target.equiv i (b.xi.onH i x))

namespace Presentation
variable {R S : AlgebraDG k} {b : Booth R S} {M : U} (r : Presentation b A L F Q M)

theorem comparison (i : ℤ) (hi : i ≤ 0) :
    Function.Bijective (r.arrow.actual.onH Q Q i) := by
  apply (r.arrow.bijective_iff Q Q i).mpr
  let x := (r.source.equiv i).trans (A.cohom Q Q i)
  let y := (r.target.equiv i).trans (L.cohom M M i)
  have e : ⇑(r.iso.transport i) ∘ (⇑(F.atDeg Q Q i) ∘ ⇑x) = ⇑y ∘ ⇑(b.xi.onH i) :=
    funext (r.square i)
  have h := y.bijective.comp (b.comparison i hi)
  rw [← e] at h
  have t := (Function.Bijective.of_comp_iff' (r.iso.transport i).bijective _).mp h
  constructor
  · intro a a' eq
    obtain ⟨z,rfl⟩ := x.surjective a
    obtain ⟨z',rfl⟩ := x.surjective a'
    exact congrArg x (t.injective eq)
  · intro a
    obtain ⟨z,ez⟩ := t.surjective a
    exact ⟨x z,ez⟩

include r in
theorem hasAction (u : PeriodUnit S (-2)) : Nonempty (Action A L F Q) := by
  obtain ⟨p⟩ := u.along r.target
  obtain ⟨t⟩ := L.transfer_period r.iso p
  exact ⟨⟨r.generator,r.arrow,r.comparison,t⟩⟩

def action (u : PeriodUnit S (-2)) : Action A L F Q :=
  ⟨r.generator,r.arrow,r.comparison,Classical.choice
    (L.transfer_period r.iso (Classical.choice (u.along r.target)))⟩

theorem action_arrow (u : PeriodUnit S (-2)) : (r.action u).arrow = r.arrow := rfl

end Presentation
end DG
end Cat

end HigherReconstruction.Periodic
