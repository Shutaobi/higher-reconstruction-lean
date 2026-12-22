import HigherReconstruction.PeifferNodeActualCechColumnKernelMembership31
import HigherReconstruction.PeifferNodeActualCechMatrixActionRows31

/-! A compatible matrix pair acts on the two original kernel carriers.
We express each carrier directly by the zero predicate of the actual
declared difference, so no concrete Module synthesis or chosen
linear equivalence is needed. This is a map of carriers only. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

abbrev LiteralCompletedNodeCechZeroCarrier31 (j : ℤ) :=
    {z : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k //
      literalCompletedNodeChartDifferenceLinear31 k j z = 0}

/-- Use the actual δ₀,δ₁ carriers, the same original row function, and
only the raw original overlap intertwining as the matrix condition. -/
def literalCompletedNodeCechApplyToKernelColumns31
    (m : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeU31 k))
    (n : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeW31 k))
    (hM : m.map (literalCompletedNodeResU31 k) * literalNodeCompletedMarkGauge31 k 1 =
      literalNodeCompletedMarkGauge31 k 1 * n.map (literalCompletedNodeResW31 k)) :
    (LiteralCompletedNodeCechZeroCarrier31 k 0 × LiteralCompletedNodeCechZeroCarrier31 k 1) →
      (LiteralCompletedNodeCechZeroCarrier31 k 0 × LiteralCompletedNodeCechZeroCarrier31 k 1) := by
  intro p
  let z0 := p.1.val
  let z1 := p.2.val
  let x := (z0.1,z1.1)
  let y := (z0.2,z1.2)
  have h : (literalCompletedNodeResU31 k x.1, literalCompletedNodeResU31 k x.2) =
      (literalCompletedNodeResW31 k y.1,
        literalNodeCompletedMarkFrame31 k 1 * literalCompletedNodeResW31 k y.2) :=
    (literalCompletedNodeCechColumnMatch_iff_kernels31 k z0 z1).2
      ⟨p.1.property,p.2.property⟩
  let x' := literalNodeMarkedMatrixApply31 m x
  let y' := literalNodeMarkedMatrixApply31 n y
  let z0' := (x'.1,y'.1)
  let z1' := (x'.2,y'.2)
  have hrows := literalCompletedNodeCechMatrixActionRowsMatch31 k m n hM x y
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hout : literalCompletedNodeCechColumnMatch31 k (z0'.1,z1'.1) (z0'.2,z1'.2) :=
    Prod.ext hrows.1 hrows.2
  have hz := (literalCompletedNodeCechColumnMatch_iff_kernels31 k z0' z1').1 hout
  exact (⟨z0',hz.1⟩,⟨z1',hz.2⟩)

theorem literalCompletedNodeCechApplyToKernelColumns_val31
    (m : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeU31 k))
    (n : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeW31 k))
    (hM : m.map (literalCompletedNodeResU31 k) * literalNodeCompletedMarkGauge31 k 1 =
      literalNodeCompletedMarkGauge31 k 1 * n.map (literalCompletedNodeResW31 k))
    (p : LiteralCompletedNodeCechZeroCarrier31 k 0 × LiteralCompletedNodeCechZeroCarrier31 k 1) :
    let x' := literalNodeMarkedMatrixApply31 m (p.1.val.1,p.2.val.1)
    let y' := literalNodeMarkedMatrixApply31 n (p.1.val.2,p.2.val.2)
    let z := literalCompletedNodeCechApplyToKernelColumns31 k m n hM p
    (z.1.val,z.2.val) = ((x'.1,y'.1),(x'.2,y'.2)) := rfl

#print axioms literalCompletedNodeCechApplyToKernelColumns31
#print axioms literalCompletedNodeCechApplyToKernelColumns_val31
end HigherReconstruction.ResidueDual.Node.Cech
end
