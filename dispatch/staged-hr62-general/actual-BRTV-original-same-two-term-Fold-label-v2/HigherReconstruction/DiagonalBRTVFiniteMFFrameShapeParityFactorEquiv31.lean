import HigherReconstruction.DiagonalBRTVFiniteMFFrameDZero31
import HigherReconstruction.DiagonalBRTVShapeParityLiteralInverse31

/-! Compose the actual framed parity equivalences with a differential
intertwiner before specializing the coefficient ring, labelled finite
bases, or the objects producing the frame. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
universe u
variable {A : Type u} [CommRing A] {F : A} {Q : FiniteMF A F}
variable {B C : Type} [Fintype B] [Fintype C]

def framedShapeParityFactorEquiv31
    (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O) (T : Factor A F)
    (even : Q.E ≃ₗ[A] T.size.part A 0) (odd : Q.O ≃ₗ[A] T.size.part A (-1))
    (h₀ : ∀ x : Q.E, odd (Q.d₀ x) = T.d₀ (even x))
    (h₁ : ∀ x : Q.O, even (Q.d₁ x) = T.d₁ (odd x)) :
    ShapeParityFactorEquiv31 (Q.framed b c) T where
  even := (frameEvenPartEquiv31 b c).trans even
  odd := (frameOddPartEquiv31 b c).trans odd
  d₀ := by
    apply LinearMap.ext
    intro x
    change T.d₀ (even (frameEvenPartEquiv31 b c x)) =
      odd (frameOddPartEquiv31 b c ((Q.framed b c).d₀ x))
    exact ((congrArg odd (framePart_d₀31 b c x)).trans (h₀ (frameEvenPartEquiv31 b c x))).symm
  d₁ := by
    apply LinearMap.ext
    intro x
    change T.d₁ (odd (frameOddPartEquiv31 b c x)) =
      even (frameEvenPartEquiv31 b c ((Q.framed b c).d₁ x))
    exact ((congrArg even (framePart_d₁31 b c x)).trans (h₁ (frameOddPartEquiv31 b c x))).symm

#print axioms framedShapeParityFactorEquiv31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
end
