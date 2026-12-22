import HigherReconstruction.HHBCKQuasi
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-! The literal cohomology predicate is multiplicative on the quotient. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory DGSide
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {X Y Z : Obj P}

theorem onH_id (X : Obj P) (i : ℤ) : onH (𝟙 X) i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (At.boundaries X.dg.weight X.dg.δ i).mkQ_surjective x
  rfl

theorem onH_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    onH (f ≫ g) i = (onH g i).comp (onH f i) := by
  induction f using Quotient.inductionOn with
  | _ f =>
    induction g using Quotient.inductionOn with
    | _ g =>
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := (At.boundaries X.dg.weight X.dg.δ i).mkQ_surjective x
      rfl

instance quasi_multiplicative (P : DGSide M Q) : (quasi P).IsMultiplicative where
  id_mem X i := by rw [onH_id]; exact Function.bijective_id
  comp_mem f g hf hg i := by
    rw [onH_comp]
    exact (hg i).comp (hf i)

#print axioms onH_id
#print axioms onH_comp
#print axioms quasi_multiplicative
end HigherReconstruction.HHBarMap.LiteralK
end
