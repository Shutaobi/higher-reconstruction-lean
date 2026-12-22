import D5ActualAtlasFiniteIntersectionCore

/-! The exact Stacks 01SD boundary, specialized only to a
Cartesian square over a literal map between affine schemes.
This packages the external affine-morphism statement without
pretending any arbitrary open immersion is affine. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

structure NativeActualStacks01SDAffineBaseChange where
  onSpecSquare : ∀ {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
    (f : Y ⟶ X) (π : X ⟶ Spec R) (ρ : Y ⟶ Spec S) (a : R ⟶ S),
    IsPullback f ρ π (Spec.map a) →
      ∀ W : X.Opens, IsAffineOpen W → IsAffineOpen (f ⁻¹ᵁ W)

#print axioms NativeActualStacks01SDAffineBaseChange
end HigherReconstruction.D5ActualAffine
end
