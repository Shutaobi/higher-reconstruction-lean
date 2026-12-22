import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneSlopePacket31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldEvolutionRow31

/-! The actual Ω₁ source evolution is detected by the already installed
slope packet. Both the curvature condition and the original finite
CompletedInterval row keep the literal polynomial and signed odd wire.
No tensor subtraction expression or comparison of alternate intervals
is introduced. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_oldEvolutionRow_iff31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    (A.curv X 1).val m = 0 ↔ nativePolyOmegaOne_oldEvolutionRow31 o W z m := by
  intro A X
  let V := Weight.Trunc k I W 1 m
  let U := Weight.Trunc k I W 0 m
  let D : U →ₗ[k] V := 0
  let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  have p : Line.OmegaOneSlopePacket31 (k:=k) (V:=V) (U:=U) D R L x y y₁
      ((A.horizontal X 1).val m) ((A.vertical X 1).val m)
      ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m) :=
    nativePolyOmegaOne_slopePacket31 o W z m
  exact Line.OmegaOneSlopePacket31.certify p

#print axioms nativePolyOmegaOne_oldEvolutionRow_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
