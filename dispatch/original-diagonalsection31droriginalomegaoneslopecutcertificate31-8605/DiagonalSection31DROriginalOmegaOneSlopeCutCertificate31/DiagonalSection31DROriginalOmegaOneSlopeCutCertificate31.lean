import HigherReconstruction.DiagonalSection31DROriginalOmegaOneSlopePacket31

/-! Form a certificate from the seven already verified signed reads,
without asking elaboration to infer the native quotient coordinates
from the expanded old polynomial equation. The equation retained by
the certificate is exactly the one certified by the frozen slope packet. -/
noncomputable section

namespace HigherReconstruction.HRForms.Line

open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k V U : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

def omegaOneOldSlopeEquation31
    (D : U →ₗ[k] V) (R : V →ₗ[k] U →ₗ[k] V)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) : Prop :=
  Polynomial.derivative.lTensor V x = D.rTensor (Polynomial k) y + bracket R x y

structure OmegaOneSlopeCutCertificate31
    (D : U →ₗ[k] V) (R : V →ₗ[k] U →ₗ[k] V)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k)
    (C : V ⊗[k] Forms k 1) : Prop where
  equation : C = 0 ↔ omegaOneOldSlopeEquation31 D R x y

theorem OmegaOneSlopePacket31.toCutCertificate31
    {D : U →ₗ[k] V} {R : V →ₗ[k] U →ₗ[k] V} {L : U →ₗ[k] V →ₗ[k] V}
    {x : V ⊗[k] Polynomial k} {y : U ⊗[k] Polynomial k}
    {y₁ : U ⊗[k] ↥(piece k 1 1)} {H T B₀ B₁ C : V ⊗[k] Forms k 1}
    (p : OmegaOneSlopePacket31 D R L x y y₁ H T B₀ B₁ C) :
    OmegaOneSlopeCutCertificate31 D R x y C :=
  ⟨p.certify⟩

#print axioms OmegaOneSlopePacket31.toCutCertificate31
end HigherReconstruction.HRForms.Line
end
