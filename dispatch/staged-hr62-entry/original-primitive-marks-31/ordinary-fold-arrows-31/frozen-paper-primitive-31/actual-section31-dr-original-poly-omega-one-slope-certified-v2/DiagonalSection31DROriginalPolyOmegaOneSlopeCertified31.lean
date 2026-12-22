import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneSlopePacketCertificate31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldEvolutionRow31

/-! Read the precise original completed-interval equation from the
certified native slope. Only the definitional fold of the old row
appears here: D=0, the original R, and the same two polynomial wires. -/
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
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let C : V ⊗[k] Forms k 1 := (A.curv X 1).val m
  have cert : Line.OmegaOneSlopeCutCertificate31 (k:=k) (V:=V) (U:=U) D R x y C :=
    nativePolyOmegaOne_slopeCertificate31 o W z m
  have hfold : Line.omegaOneOldSlopeEquation31 (k:=k) (V:=V) (U:=U) D R x y ↔
      nativePolyOmegaOne_oldEvolutionRow31 o W z m := by
    unfold Line.omegaOneOldSlopeEquation31 nativePolyOmegaOne_oldEvolutionRow31
    exact Iff.rfl
  exact (Line.OmegaOneSlopeCutCertificate31.equation (k:=k) (V:=V) (U:=U)
    (D:=D) (R:=R) (x:=x) (y:=y) (C:=C) cert).trans hfold

#print axioms nativePolyOmegaOne_oldEvolutionRow_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
