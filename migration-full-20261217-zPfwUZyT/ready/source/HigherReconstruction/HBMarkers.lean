import HigherReconstruction.HBColumns

/-!
# The five original clipped idempotents act on the five labelled columns
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q M : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 1300000

open FiniteQuotient FiniteQuotient.Standard
namespace Atlas
variable (D : Atlas R Γ M)



variable (t : R) {i : Γ →ₐ[R] P} {d : P →ₗ[R] Q} (z : Function.Exact i.toLinearMap d)

theorem labelled (x : M) (j k : Tag) :
    D.restrict t z (D.mark j x) k =
      if k=j then D.restrict t z x k else 0 := by
  apply Subtype.ext
  rw [D.restrict_at,D.on_mark,←mul_assoc,D.orthogonal]
  by_cases h : k=j
  · rw [if_pos h,if_pos h,D.restrict_at]
  · rw [if_neg h,if_neg h,zero_mul,map_zero,map_zero]
    rfl

#print axioms labelled

end Atlas
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

