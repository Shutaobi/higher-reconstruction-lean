import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31

/-! A finite degree-one Ω₁ packet.  The coefficient spaces are parameters
here, so checking its identities does not expand an installed quotient.
Every field is a finite tensor or a check of an exact installed row. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k V U : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

structure OmegaOneSlopePacket31 (D : U →ₗ[k] V)
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k)
    (y₁ : U ⊗[k] ↥(piece k 1 1))
    (H T B₀ B₁ C : V ⊗[k] Forms k 1) : Prop where
  sum_read : C = H + T + (2:k)⁻¹ • (B₀ + B₁)
  horizontal_read : H = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁)
  vertical_read : T = (dpoly31 k).lTensor V (Polynomial.derivative.lTensor V x)
  right_read : B₀ = binary 1 (-1) 0 1 R ((polyPiece31 k).lTensor V x) y₁
  left_read : B₁ = binary 1 0 1 0 L y₁ ((polyPiece31 k).lTensor V x)
  odd_read : y₁ = -((dpolyPiece31 k).lTensor U y)
  swap : ∀ v u, L u v = R v u

namespace OmegaOneSlopePacket31
variable {D : U →ₗ[k] V} {R : V →ₗ[k] U →ₗ[k] V} {L : U →ₗ[k] V →ₗ[k] V}
    {x : V ⊗[k] Polynomial k} {y : U ⊗[k] Polynomial k}
    {y₁ : U ⊗[k] ↥(piece k 1 1)} {H T B₀ B₁ C : V ⊗[k] Forms k 1}

theorem certify (p : OmegaOneSlopePacket31 D R L x y y₁ H T B₀ B₁ C) :
    C = 0 ↔ Polynomial.derivative.lTensor V x =
      D.rTensor (Polynomial k) y + bracket R x y :=
  evolution_fromOriginalReads31 D R L p.swap x y y₁ H T B₀ B₁ C p.sum_read
    p.horizontal_read p.vertical_read p.right_read p.left_read p.odd_read

theorem read (p : OmegaOneSlopePacket31 D R L x y y₁ H T B₀ B₁ C) (h : C = 0) :
    Polynomial.derivative.lTensor V x = D.rTensor (Polynomial k) y + bracket R x y :=
  p.certify.mp h

theorem write (p : OmegaOneSlopePacket31 D R L x y y₁ H T B₀ B₁ C)
    (h : Polynomial.derivative.lTensor V x = D.rTensor (Polynomial k) y + bracket R x y) :
    C = 0 := p.certify.mpr h

#print axioms certify
#print axioms read
#print axioms write
end OmegaOneSlopePacket31
end HigherReconstruction.HRForms.Line
end
