import HigherReconstruction.HHBCKMultiplicative
import HigherReconstruction.HHBCKOre
import HigherReconstruction.HHBCKEqualize
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-! Proof of the left calculus of fractions for actual dg module
quasi-isomorphisms. Both Ore squares and post-equalizers are specified
by cones of explicit closed maps. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {X Y Z : Obj P}

theorem left_fraction (s : Z ⟶ X) (f : Z ⟶ Y) (hs : quasi P s) :
    ∃ ψ : (quasi P).LeftFraction X Y, f ≫ ψ.s = s ≫ ψ.f := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction f using Quotient.inductionOn with
    | _ f =>
      exact ⟨{ Y' := (s.pushMap f).coneObj, f := asClass (s.pushLeft f),
               s := asClass (s.pushMap f).coneIn, hs := s.push_quasi f hs },
        s.push_square f⟩

instance quasi_left_fractions (P : DGSide M Q) : (quasi P).HasLeftCalculusOfFractions where
  exists_leftFraction := by
    intro X Y φ
    exact left_fraction φ.s φ.f φ.hs
  ext := by
    intro Z X Y f g s hs h
    induction s using Quotient.inductionOn with
    | _ s =>
      induction f using Quotient.inductionOn with
      | _ f =>
        induction g using Quotient.inductionOn with
        | _ g =>
          obtain ⟨W,t,ht,e⟩ := s.equalize f g hs h
          exact ⟨W,t,ht,e⟩

#print axioms left_fraction
#print axioms quasi_left_fractions
end HigherReconstruction.HHBarMap.LiteralK
end
