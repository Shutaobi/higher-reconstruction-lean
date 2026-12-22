import HigherReconstruction.D5GeoCechPositive

/-! Exactness moves across the actual linear slot comparisons once
the two maps on each side are identified by their signed squares. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u v
variable {R : Type u} [CommRing R]
variable {P Q S P' Q' S' : Type v} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup S]
variable [AddCommGroup P'] [AddCommGroup Q'] [AddCommGroup S']
variable [Module R P] [Module R Q] [Module R S] [Module R P'] [Module R Q'] [Module R S']

theorem actualCechExact_of_slot_squares (u : P ≃ₗ[R] P') (v : Q ≃ₗ[R] Q') (w : S ≃ₗ[R] S')
    {f : P →ₗ[R] Q} {g : Q →ₗ[R] S} {f' : P' →ₗ[R] Q'} {g' : Q' →ₗ[R] S'}
    (h : Function.Exact f g)
    (square₀ : ∀ x, v (f x) = f' (u x))
    (square₁ : ∀ y, w (g y) = g' (v y)) :
    Function.Exact f' g' := by
  refine recast_pair (transport_pair u v w h) ?_ ?_
  · intro z
    change f' z = v (f (u.symm z))
    rw [square₀, u.apply_symm_apply]
  · intro z
    change g' z = w (g (v.symm z))
    rw [square₁, v.apply_symm_apply]

#print axioms actualCechExact_of_slot_squares
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
