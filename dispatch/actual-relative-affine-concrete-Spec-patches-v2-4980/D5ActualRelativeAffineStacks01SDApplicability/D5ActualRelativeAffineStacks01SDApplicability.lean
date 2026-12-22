import D5ActualSpecOpenPresentation

/-! The exact [01SD] input specialized to a Cartesian square over
a map between literal affine schemes. An affine chart is named by
an actual Spec witness with exact range. No implication about an
arbitrary open immersion being affine is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

structure NativeActualStacks01SDAffineBaseChange where
  onSpecSquare : ∀ {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
    (f : Y ⟶ X) (π : X ⟶ Spec R) (ρ : Y ⟶ Spec S) (a : Spec S ⟶ Spec R),
    IsPullback f ρ π a →
      ∀ W : X.Opens, NativeActualSpecOpenPresentation W → NativeActualSpecOpenPresentation (f ⁻¹ᵁ W)

#print axioms NativeActualStacks01SDAffineBaseChange
end HigherReconstruction.D5ActualAffine
end
