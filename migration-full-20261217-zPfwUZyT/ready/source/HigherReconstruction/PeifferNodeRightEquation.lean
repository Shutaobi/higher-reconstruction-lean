import HigherReconstruction.PeifferNodeMorse

/-! # Return to the raw equation after the normalized point comparison -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar MvPowerSeries
universe u
variable {k I J U : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing U] [Algebra k U]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 4500

theorem unchanged (A : Split k I J) (h : A.h = 0) :
    A.normalized.potential = A.potential := by
  rw [Data.potential,A.zero_iff.mp h,Split.potential,h]
  rfl

namespace Equation
variable (E : Equation k I U) (M : Morse k)

theorem right_equation (m : Marking (E.split M).normalized.cols)
    (zero : m.body = 0) (h : (E.split M).h = 0) : E.IsNode := by
  let A := E.split M
  have b := m.equation A.normalized.full_splits
  rw [Residual.perturbed,zero,map_zero,map_zero,map_zero,add_zero,unchanged A h] at b
  let e := m.disk.trans (E.move M).symm
  have eq : e (Division.relation PowerSeries.X) = E.F := by
    apply (E.move M).injective
    rw [show e = m.disk.trans (E.move M).symm from rfl,AlgEquiv.trans_apply,(E.move M).apply_symm_apply,E.moved M]
    exact b
  refine ⟨e,eq,?_⟩
  rw [Division.equation,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun f : MvPowerSeries I k => Ideal.span {f}) eq

#print axioms unchanged
#print axioms right_equation
end Equation
end HigherReconstruction.ResidueDual.Node.Chart

