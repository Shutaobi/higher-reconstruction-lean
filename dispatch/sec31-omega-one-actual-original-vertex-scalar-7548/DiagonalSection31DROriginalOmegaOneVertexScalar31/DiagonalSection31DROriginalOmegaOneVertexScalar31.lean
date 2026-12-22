import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCompletedWires31
import HigherReconstruction.HRFormsAxis

/-! At either vertex of the actual one-simplex, the original
A.restrict on the very same completed wires reads the old time
evaluation on every cut.  This is a scalar read on the same
carrier, not an assertion of the MC or Arc equations. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
open HigherReconstruction.OddRoof.CompletedInterval (ev)
variable {k : Type} [Field k]

private theorem tensorScalar_read31 {V : Type} [AddCommGroup V] [Module k V]
    (u : Fin 2) (b : V ⊗[k] Polynomial k) :
    TensorProduct.rid k V
      ((asScalar k).toLinearMap.lTensor V
        ((pullPiece k (n:=1) (m:=0) (fun _ : Fin 1 => u) 0).lTensor V
          ((Line.polyPiece31 k).lTensor V b))) =
      TensorProduct.rid k V
        ((point k).toLinearEquiv.toLinearMap.lTensor V
          ((pull k (fun _ : Fin 1 => u)).toLinearMap.lTensor V
            ((Line.poly31 k).toLinearMap.lTensor V b))) := by
  induction b with
  | zero => simp only [map_zero]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | tmul v p =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rfl

namespace Ops
variable [CharZero k] (A : Ops k)

theorem omegaWireCoords_vertexScalar_at31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31)
    (u : Fin 2) (m : ℕ) :
    TensorProduct.rid k ((A.D 1).G m)
      ((asScalar k).toLinearMap.lTensor ((A.D 1).G m)
        ((A.restrict (fun _ : Fin 1 => u) (A.omegaWireCoords31 z) 0).val m)) =
      ev (if u = 0 then (1:k) else 0) (z.1.val m) := by
  change TensorProduct.rid k ((A.D 1).G m)
      ((asScalar k).toLinearMap.lTensor ((A.D 1).G m)
        ((pullPiece k (n:=1) (m:=0) (fun _ : Fin 1 => u) 0).lTensor ((A.D 1).G m)
          ((A.omegaWireCoords31 z 0).val m))) = _
  rw [A.omegaWireCoords_even_at31 z m]
  exact (tensorScalar_read31 u (z.1.val m)).trans (Line.vertex_tensor31 u (z.1.val m))

#print axioms omegaWireCoords_vertexScalar_at31
end Ops
end HigherReconstruction.HRForms
end
