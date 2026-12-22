import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneSlopePacket31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneSlopeCutCertificate31

/-! A named specification for the actual source cut. The theorem
producing it is opaque and closes the packet bridge in its own
already fixed coordinates. The old evolution-row proposition is
not imported when producing the certificate. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

def NativePolyOmegaOneSlopeCertificateSpec31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) : Prop :=
  let A := polyOps k o W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  let U := Weight.Trunc k I W 0 m
  let D : U →ₗ[k] V := 0
  let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let C : V ⊗[k] Forms k 1 := (A.curv X 1).val m
  Line.OmegaOneSlopeCutCertificate31 (k:=k) (V:=V) (U:=U) D R x y C

theorem nativePolyOmegaOne_slopeCertificate31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    NativePolyOmegaOneSlopeCertificateSpec31 o W z m := by
  let A := polyOps k o W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  let U := Weight.Trunc k I W 0 m
  let D : U →ₗ[k] V := 0
  let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let H : V ⊗[k] Forms k 1 := (A.horizontal X 1).val m
  let T : V ⊗[k] Forms k 1 := (A.vertical X 1).val m
  let B₀ : V ⊗[k] Forms k 1 := (A.term X 1 0).val m
  let B₁ : V ⊗[k] Forms k 1 := (A.term X 1 1).val m
  let C : V ⊗[k] Forms k 1 := (A.curv X 1).val m
  change Line.OmegaOneSlopeCutCertificate31 (k:=k) (V:=V) (U:=U) D R x y C
  let convert : nativePolyOmegaOne_slopePacketProp31 o W z m →
      Line.OmegaOneSlopeCutCertificate31 (k:=k) (V:=V) (U:=U) D R x y C :=
    Line.OmegaOneSlopePacket31.toCutCertificate31 (k:=k) (V:=V) (U:=U)
      (D:=D) (R:=R) (L:=L) (x:=x) (y:=y) (y₁:=y₁) (H:=H) (T:=T) (B₀:=B₀) (B₁:=B₁) (C:=C)
  exact convert (nativePolyOmegaOne_slopePacket31 o W z m)

#print axioms NativePolyOmegaOneSlopeCertificateSpec31
#print axioms nativePolyOmegaOne_slopeCertificate31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
