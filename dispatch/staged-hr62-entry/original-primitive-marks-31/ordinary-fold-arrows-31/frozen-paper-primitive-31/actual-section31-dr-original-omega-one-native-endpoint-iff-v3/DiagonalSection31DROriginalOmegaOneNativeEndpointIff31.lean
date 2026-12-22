import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEndpointIff31
import HigherReconstruction.DiagonalSection31DROriginalPolyPointEquiv31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenPointEquiv31

/-! The actual 0/1 faces of the very same Ω₁ carrier read the old first
and last polynomials, on the exact fixed source/target unit points.
These are converses at arbitrary compatible wires, not merely the
forward implication on elements already known to be MC arcs. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (ev)
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {o : Weight.Labels I} {P : Palette k I} {W : ℕ}

theorem nativePolyOmegaOne_endpoint_iff31
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0)
    (u : Left o W k) (e : Fin 2) :
    let A := polyOps k o W
    A.restrict (fun _ : Fin 1 => e) (A.omegaWireCoords31 z) =
      (nativePolyPointEquiv31 o W u).val ↔
      ∀ m, ev (if e = 0 then (1:k) else 0) (z.1.val m) =
        Weight.window k I W 1 m (DR.Vectors.initial u) := by
  intro A
  let p := srcUnit (DR.Vectors.initial u)
  have he : (nativePolyPointEquiv31 o W u).val = A.pointEquiv.symm p :=
    nativePolyPointEquiv_val31 o W u
  rw [he, A.omegaWireCoords_endpoint_iff31 z e p]
  have hr (m : ℕ) :
      TensorProduct.rid k ((A.D 1).G m)
        ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) (p.val m)) =
        Weight.window k I W 1 m (DR.Vectors.initial u) := by
    change TensorProduct.rid k (Weight.Trunc k I W 1 m)
      ((srcAxis k I W (srcUnit (DR.Vectors.initial u))).val m) = _
    rw [srcUnit_chart]
    exact DR.Vectors.chart_at (DR.Vectors.initial u) m
  constructor
  · intro h m
    exact (h m).trans (hr m)
  · intro h m
    exact (h m).trans (hr m).symm

theorem nativeHochEvenOmegaOne_endpoint_iff31
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (u : DR.Vert P .even (W:ℤ)) (e : Fin 2) :
    let A := hochOps P W
    A.restrict (fun _ : Fin 1 => e) (A.omegaWireCoords31 z) =
      (nativeHochEvenPointEquiv31 P W u).val ↔
      ∀ m, ev (if e = 0 then (1:k) else 0) (z.1.val m) =
        IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial u) := by
  intro A
  let p := tgtUnit (DR.Hochschild.initial u)
  have he : (nativeHochEvenPointEquiv31 P W u).val = A.pointEquiv.symm p :=
    nativeHochEvenPointEquiv_val31 P W u
  rw [he, A.omegaWireCoords_endpoint_iff31 z e p]
  have hr (m : ℕ) :
      TensorProduct.rid k ((A.D 1).G m)
        ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) (p.val m)) =
        IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial u) := by
    change TensorProduct.rid k (Trunc P .even (W:ℤ) 1 m)
      ((tgtAxis P W (tgtUnit (DR.Hochschild.initial u))).val m) = _
    rw [tgtUnit_chart]
    exact DR.Hochschild.chart_at (DR.Hochschild.initial u) m
  constructor
  · intro h m
    exact (h m).trans (hr m)
  · intro h m
    exact (h m).trans (hr m).symm

#print axioms nativePolyOmegaOne_endpoint_iff31
#print axioms nativeHochEvenOmegaOne_endpoint_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
