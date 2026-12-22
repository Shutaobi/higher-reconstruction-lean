import HigherReconstruction.DiagonalGraphPointWords
import HigherReconstruction.DiagonalWalkModel

/-! Read the class of the explicit original strict axis word through
the frozen marked point restriction, rather than picking any later
representative with an equal ordinary center. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open Table.Walk (Cycle)
universe u
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem pointWords_originalAxisWord_restrictClass21 (C : Chart T b)
    (P : Hoch.Model C.geometry.dg) (R : PointWords C P.loops) (i : I) :
    R.run.run (-1) (P.cls (Cycle.fromCenter (C.axis i))) = Vector.z b i := by
  let x : P.reading.Rep := ⟨Cycle.fromCenter (C.axis i)⟩
  have hhead : (P.reading.jet x).z = (C.axis i).z := Cycle.central_head (C.axis i)
  have hstrict : (fullSource b).bar.Strict (R.rep x) := by
    apply (fullFrame b).strict_Taylor _
    intro d hd y
    apply (C.whole_full _).injective
    rw [map_zero]
    exact (R.literal x d y).trans (Cycle.central_positive (C.axis i) C.Kpoint d hd _)
  have hrep : R.rep x = Vector.axisCycle b i := by
    apply C.fullHead_injective _ _ hstrict ⟨_,rfl⟩
    rw [R.ordinary,hhead,C.fullHead_axis]
  exact (R.induces x).trans (congrArg (fun z : (fullSource b).bar.cycles (-1) =>
    (fullSource b).bar.cls (-1) z) hrep)

#print axioms pointWords_originalAxisWord_restrictClass21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
