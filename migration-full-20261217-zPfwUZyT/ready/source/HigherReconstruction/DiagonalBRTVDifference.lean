import HigherReconstruction.DiagonalBRTVGauge
import HigherReconstruction.DiagonalBRTVIdentity
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

def Related (x y : zeroEnd U) : Prop :=
  ∃ t : (Maps U U).X (-1), x-y = (Maps U U).d (-1) t

namespace Related
variable {x x' y y' z : zeroEnd U}

theorem refl (x : zeroEnd U) : Related x x :=
  ⟨0,(sub_self _).trans (map_zero _).symm⟩

theorem symm (h : Related x y) : Related y x := by
  obtain ⟨t,e⟩ := h
  refine ⟨-t,?_⟩
  rw [map_neg,← e,neg_sub]

theorem trans (h : Related x y) (g : Related y z) : Related x z := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,f⟩ := g
  refine ⟨a+b,?_⟩
  rw [map_add,← e,← f,sub_add_sub_cancel]

theorem right (h : Related x x') (a : y ∈ cycles U) : Related (x*y) (x'*y) := by
  obtain ⟨t,e⟩ := h
  refine ⟨product (add_zero (-1)) y t,?_⟩
  rw [← sub_mul,product_d (add_zero (-1)) y t ((cycle_iff _).mp a),e]
  rfl

theorem left (h : Related y y') (a : x ∈ cycles U) : Related (x*y) (x*y') := by
  obtain ⟨t,e⟩ := h
  refine ⟨Characteristic.Upper.op (zero_add (-1)) x t,?_⟩
  rw [← mul_sub,e,Characteristic.Upper.op_d,(cycle_iff _).mp a,map_zero,
    LinearMap.zero_apply,zero_add]
  rfl

theorem mul (h : Related x x') (g : Related y y')
    (a : x' ∈ cycles U) (b : y ∈ cycles U) : Related (x*y) (x'*y') :=
  (h.right b).trans (g.left a)

#print axioms trans
#print axioms mul
end Related
end HigherReconstruction.PointRecovery.Projector
end
