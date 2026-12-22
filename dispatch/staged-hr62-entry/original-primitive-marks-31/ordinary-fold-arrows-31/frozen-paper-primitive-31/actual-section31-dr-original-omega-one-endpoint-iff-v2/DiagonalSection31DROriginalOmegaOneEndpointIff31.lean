import HigherReconstruction.DiagonalSection31DROriginalOmegaOneVertexScalar31
import HigherReconstruction.HRFormsPointZero

/-! The original Ω₁ face equalities are equivalent to polynomial
endpoint evaluation on every original cut. The same pointEquiv and
scalar identification are used in both directions. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open HigherReconstruction.OddRoof.CompletedInterval (ev)
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaWireCoords_endpoint_iff31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31)
    (u : Fin 2) (q : (A.D 1).Limit (piece k 0 0)) :
    A.restrict (fun _ : Fin 1 => u) (A.omegaWireCoords31 z) = A.pointEquiv.symm q ↔
      ∀ m : ℕ, ev (if u = 0 then (1:k) else 0) (z.1.val m) =
        TensorProduct.rid k ((A.D 1).G m)
          ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) (q.val m)) := by
  let Y : A.Zero 0 := A.restrict (fun _ : Fin 1 => u) (A.omegaWireCoords31 z)
  let P : (A.D 1).Limit (piece k 0 0) ≃ (A.D 1).Limit k :=
    (A.D 1).changeEquiv (U:=↥(piece k 0 0)) (V:=k) (asScalar k)
  let scal (m : ℕ) (p : A.Zero 0) :=
    TensorProduct.rid k ((A.D 1).G m) ((P (A.pointEquiv p)).val m)
  have hr (m : ℕ) : scal m Y = ev (if u = 0 then (1:k) else 0) (z.1.val m) :=
    A.omegaWireCoords_vertexScalar_at31 z u m
  have hq (m : ℕ) : scal m (A.pointEquiv.symm q) =
      TensorProduct.rid k ((A.D 1).G m)
        ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) (q.val m)) := by
    change TensorProduct.rid k ((A.D 1).G m) ((P (A.pointEquiv (A.pointEquiv.symm q))).val m) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change Y = A.pointEquiv.symm q ↔ _
  constructor
  · intro h m
    exact (hr m).symm.trans ((congrArg (scal m) h).trans (hq m))
  · intro h
    apply A.pointEquiv.injective
    apply P.injective
    apply Subtype.ext
    funext m
    apply (TensorProduct.rid k ((A.D 1).G m)).injective
    exact (hr m).trans ((h m).trans (hq m).symm)

#print axioms omegaWireCoords_endpoint_iff31
end HigherReconstruction.HRForms.Ops
end
