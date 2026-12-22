import D5ActualAffineCBHPathPresentation

/-! The ordinary affine D₅ path quotient is determined by the
complete marked vertex/arrow list (including the extending pair).
This is an algebraic uniqueness statement about the raw quotient,
not an identification of it with an endomorphism algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation

universe u v
variable {R : Type u} [CommRing R] (lam : Option V → R)
variable {H : Type v} [Ring H] [Algebra R H]

theorem algebraHom_ext_on_marked_generators {f g : Pi lam →ₐ[R] H}
    (he : ∀ i, f (e lam i) = g (e lam i))
    (hx : ∀ a, f (X lam a) = g (X lam a))
    (hu : f (U lam) = g (U lam))
    (hz : f (Z lam) = g (Z lam)) : f = g := by
  apply RingQuot.ringQuot_ext' R f g
  apply FreeAlgebra.hom_ext
  funext l
  cases l with
  | point i => exact he i
  | arrow a => exact hx a
  | out => exact hu
  | back => exact hz

#print axioms algebraHom_ext_on_marked_generators
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
