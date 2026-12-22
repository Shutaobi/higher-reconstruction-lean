import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldCurvatureImage31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualTensorDetect31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldCurvatureRow31

/-! The degree-zero polynomial curvature restriction for the actual
source one-simplex. We apply the verified injective polynomial
inclusion to the literal old Schouten row, not to a differently
truncated interval. The slope and the two face equations are separate. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_oldCurvatureCut_iff31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    let V := Weight.Trunc k I W 1 m
    let E := Weight.Trunc k I W 2 m
    let R : V →ₗ[k] V →ₗ[k] E := DR.Vectors.op o k W 1 1 m
    let x : V ⊗[k] Polynomial k := z.1.val m
    let B : E ⊗[k] Polynomial k := HigherReconstruction.OddRoof.CompletedInterval.bracket
      (k:=k) (V:=V) (U:=V) (W:=E) R x x
    (A.curv X 0).val m = 0 ↔ (2:k)⁻¹ • B = 0 := by
  intro A X V E R x B
  let F := (Line.poly31 k).toLinearMap.lTensor E
  let y : E ⊗[k] Polynomial k := (2:k)⁻¹ • B
  have eq : (A.curv X 0).val m = F y := nativePolyOmegaOne_oldCurvatureImage31 o W z m
  have hinj : Function.Injective F := Line.poly_tensor_injective31 k E
  change (A.curv X 0).val m = 0 ↔ y = 0
  exact ⟨fun e => hinj (eq.symm.trans (e.trans (map_zero F).symm)),
    fun e => eq.trans ((congrArg F e).trans (map_zero F))⟩

theorem nativePolyOmegaOne_oldCurvatureRow_iff31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    (A.curv X 0).val m = 0 ↔ nativePolyOmegaOne_oldCurvatureRow31 o W z m := by
  intro A X
  have h := nativePolyOmegaOne_oldCurvatureCut_iff31 o W z m
  dsimp only [nativePolyOmegaOne_oldCurvatureRow31]
  rw [LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add]
  exact h

#print axioms nativePolyOmegaOne_oldCurvatureCut_iff31
#print axioms nativePolyOmegaOne_oldCurvatureRow_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
