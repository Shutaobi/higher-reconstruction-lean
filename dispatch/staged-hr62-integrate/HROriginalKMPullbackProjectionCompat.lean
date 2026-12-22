import Mathlib.AlgebraicGeometry.Gluing

/-! Transport exactly the equal test maps on a proposed pullback
to the chosen pullback via its certified isomorphism. -/
open CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackProjectionCompat
universe u v
variable {C : Type u} [Category.{v} C]

theorem pullback_projections_compatible {A B D P Z : C}
    {a : A ⟶ D} {b : B ⟶ D} [HasPullback a b]
    {p : P ⟶ A} {q : P ⟶ B} {l : A ⟶ Z} {r : B ⟶ Z}
    (h : IsPullback p q a b) (c : p ≫ l = q ≫ r) :
    pullback.fst a b ≫ l = pullback.snd a b ≫ r := by
  apply (cancel_epi h.isoPullback.hom).mp
  rw [← Category.assoc, ← Category.assoc, h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  exact c

#print axioms pullback_projections_compatible
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackProjectionCompat
