import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneSlopePacket31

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

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_slopeCertificate31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    let V := Weight.Trunc k I W 1 m
    let U := Weight.Trunc k I W 0 m
    let D : U →ₗ[k] V := 0
    let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
    let x : V ⊗[k] Polynomial k := z.1.val m
    let y : U ⊗[k] Polynomial k := z.2.val m
    let C : V ⊗[k] Forms k 1 := (A.curv X 1).val m
    Line.OmegaOneSlopeCutCertificate31 (k:=k) (V:=V) (U:=U) D R x y C := by
  intro A X V U D R x y C
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let H : V ⊗[k] Forms k 1 := (A.horizontal X 1).val m
  let T : V ⊗[k] Forms k 1 := (A.vertical X 1).val m
  let B₀ : V ⊗[k] Forms k 1 := (A.term X 1 0).val m
  let B₁ : V ⊗[k] Forms k 1 := (A.term X 1 1).val m
  have p : Line.OmegaOneSlopePacket31 (k:=k) (V:=V) (U:=U) D R L x y y₁ H T B₀ B₁ C :=
    nativePolyOmegaOne_slopePacket31 o W z m
  exact Line.OmegaOneSlopePacket31.toCutCertificate31 (k:=k) (V:=V) (U:=U)
    (D:=D) (R:=R) (L:=L) (x:=x) (y:=y) (y₁:=y₁) (H:=H) (T:=T) (B₀:=B₀) (B₁:=B₁) (C:=C) p

#print axioms nativePolyOmegaOne_slopeCertificate31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
