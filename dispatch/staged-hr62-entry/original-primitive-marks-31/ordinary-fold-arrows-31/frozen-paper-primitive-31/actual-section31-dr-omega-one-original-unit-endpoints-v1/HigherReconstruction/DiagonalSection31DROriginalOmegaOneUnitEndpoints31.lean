import HigherReconstruction.DiagonalSection31DROriginalOmegaOneVertexScalar31
import HigherReconstruction.HRFormsPointZero

/-! Read both endpoint equalities of the same completed one-simplex.
The selected targets are points of the original Ω0 carrier, via its
unchanged pointEquiv. Applying this to the two unit sections uses the
old endpoint data, and does not assert any curvature equation. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open scoped TensorProduct
open HigherReconstruction.OddRoof.CompletedInterval (ev)
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaWireCoords_unitEndpoints31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31)
    (left right : (A.D 1).Limit (piece k 0 0))
    (h₀ : ∀ m : ℕ, ev (0:k) (z.1.val m) = TensorProduct.rid k ((A.D 1).G m)
      ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) (left.val m)))
    (h₁ : ∀ m : ℕ, ev (1:k) (z.1.val m) = TensorProduct.rid k ((A.D 1).G m)
      ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) (right.val m))) :
    A.restrict (fun _ : Fin 1 => (1 : Fin 2)) (A.omegaWireCoords31 z) = A.pointEquiv.symm left ∧
    A.restrict (fun _ : Fin 1 => (0 : Fin 2)) (A.omegaWireCoords31 z) = A.pointEquiv.symm right := by
  have eq (u : Fin 2) (q : (A.D 1).Limit (piece k 0 0))
      (h : ∀ m : ℕ, ev (if u = 0 then (1:k) else 0) (z.1.val m) =
        TensorProduct.rid k ((A.D 1).G m)
          ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) (q.val m))) :
      A.restrict (fun _ : Fin 1 => u) (A.omegaWireCoords31 z) = A.pointEquiv.symm q := by
    apply A.pointEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply ((A.D 1).changeEquiv (asScalar k)).injective
    apply Subtype.ext
    funext m
    apply (TensorProduct.rid k ((A.D 1).G m)).injective
    change TensorProduct.rid k ((A.D 1).G m)
        ((asScalar k).toLinearMap.lTensor ((A.D 1).G m)
          ((A.restrict (fun _ : Fin 1 => u) (A.omegaWireCoords31 z) 0).val m)) = _
    exact (A.omegaWireCoords_vertexScalar_at31 z u m).trans (h m)
  refine ⟨eq (1:Fin 2) left (fun m => ?_),eq (0:Fin 2) right (fun m => ?_)⟩
  · simpa only [if_neg (show (1:Fin 2) ≠ 0 by decide)] using h₀ m
  · simpa only [if_pos (rfl : (0:Fin 2) = 0)] using h₁ m

#print axioms omegaWireCoords_unitEndpoints31
end HigherReconstruction.HRForms.Ops
end
