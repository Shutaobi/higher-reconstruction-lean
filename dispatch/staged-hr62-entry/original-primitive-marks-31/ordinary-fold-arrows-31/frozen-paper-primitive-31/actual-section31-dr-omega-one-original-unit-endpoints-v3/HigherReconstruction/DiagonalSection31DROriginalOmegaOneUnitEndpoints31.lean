import HigherReconstruction.DiagonalSection31DROriginalOmegaOneVertexScalar31
import HigherReconstruction.HRFormsPointZero
import HigherReconstruction.HRFormsActualOps

/-! Read both endpoint equalities of the same completed one-simplex.
The selected targets are points of the original Ω0 carrier, via its
unchanged pointEquiv. Applying this to the two unit sections uses the
old endpoint data, and does not assert any curvature equation. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open scoped TensorProduct
open HigherReconstruction.OddRoof.CompletedInterval (ev)
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

private theorem omegaWireCoords_unitEndpoints31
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

end HigherReconstruction.HRForms.Ops

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (ev)
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {W : ℕ} {o : Weight.Labels I} {P : Palette k I}

theorem nativePolyOmega_unitEndpoints31 (u v : Left o W k) (z : DR.Vectors.Omega u v) :
    let A := polyOps k o W
    A.restrict (fun _ : Fin 1 => (1 : Fin 2)) (A.omegaWireCoords31 z.val) =
        A.pointEquiv.symm (srcUnit (DR.Vectors.initial u)) ∧
    A.restrict (fun _ : Fin 1 => (0 : Fin 2)) (A.omegaWireCoords31 z.val) =
        A.pointEquiv.symm (srcUnit (DR.Vectors.initial v)) := by
  dsimp only
  apply HigherReconstruction.HRForms.Ops.omegaWireCoords_unitEndpoints31 (polyOps k o W) z.val
  · intro m
    have hs : ev (0:k) (z.val.1.val m) = Weight.window k I W 1 m (DR.Vectors.initial u) :=
      (show DR.Vectors.level u v m (z.val.1.val m) (z.val.2.val m) from z.property m).start
    change _ = TensorProduct.rid k (Weight.Trunc k I W 1 m)
      ((srcAxis k I W (srcUnit (DR.Vectors.initial u))).val m)
    simpa only [srcUnit_chart, DR.Vectors.chart_at] using hs
  · intro m
    have hs : ev (1:k) (z.val.1.val m) = Weight.window k I W 1 m (DR.Vectors.initial v) :=
      (show DR.Vectors.level u v m (z.val.1.val m) (z.val.2.val m) from z.property m).finish
    change _ = TensorProduct.rid k (Weight.Trunc k I W 1 m)
      ((srcAxis k I W (srcUnit (DR.Vectors.initial v))).val m)
    simpa only [srcUnit_chart, DR.Vectors.chart_at] using hs

theorem nativeHochOmega_unitEndpoints31 (u v : DR.Vert P .even (W:ℤ))
    (z : DR.Hochschild.Omega u v) :
    let A := hochOps P W
    A.restrict (fun _ : Fin 1 => (1 : Fin 2)) (A.omegaWireCoords31 z.val) =
        A.pointEquiv.symm (tgtUnit (DR.Hochschild.initial u)) ∧
    A.restrict (fun _ : Fin 1 => (0 : Fin 2)) (A.omegaWireCoords31 z.val) =
        A.pointEquiv.symm (tgtUnit (DR.Hochschild.initial v)) := by
  dsimp only
  apply HigherReconstruction.HRForms.Ops.omegaWireCoords_unitEndpoints31 (hochOps P W) z.val
  · intro m
    have hs : ev (0:k) (z.val.1.val m) =
        IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial u) :=
      (show DR.Hochschild.level u v m (z.val.1.val m) (z.val.2.val m) from z.property m).start
    change _ = TensorProduct.rid k (Trunc P .even (W:ℤ) 1 m)
      ((tgtAxis P W (tgtUnit (DR.Hochschild.initial u))).val m)
    simpa only [tgtUnit_chart, DR.Hochschild.chart_at] using hs
  · intro m
    have hs : ev (1:k) (z.val.1.val m) =
        IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial v) :=
      (show DR.Hochschild.level u v m (z.val.1.val m) (z.val.2.val m) from z.property m).finish
    change _ = TensorProduct.rid k (Trunc P .even (W:ℤ) 1 m)
      ((tgtAxis P W (tgtUnit (DR.Hochschild.initial v))).val m)
    simpa only [tgtUnit_chart, DR.Hochschild.chart_at] using hs

#print axioms nativePolyOmega_unitEndpoints31
#print axioms nativeHochOmega_unitEndpoints31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
