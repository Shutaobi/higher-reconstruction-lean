import HigherReconstruction.DiagonalBRTVIdem
import HigherReconstruction.DiagonalBRTVGauge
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

open Newton
open Characteristic.Upper (op op_d)

def rules (U : Probe (R k I) p) : Rules (R k I) (zeroEnd U) ((Maps U U).X (-1)) where
  δ := (Maps U U).d (-1)
  α := op (U:=U) (V:=U) (W:=U) (zero_add (-1))
  z := cycles U
  dz h := (Maps U U).dd (-1) h
  act {x} hx h := by
    change (Maps U U).d (-1) (op (zero_add (-1)) x h) = _
    have e := (cycle_iff x).mp hx
    rw [op_d,e,map_zero,LinearMap.zero_apply,zero_add]
    rfl

variable [Fintype I]

theorem strict {x : zeroEnd U} (hx : x ∈ cycles U)
    (h : (Maps U U).X (-1)) (e : (x*x-x : zeroEnd U) = (Maps U U).d (-1) h)
    (small : (x*x-x : zeroEnd U) ∈ origin U U 0) :
    ∃ q : zeroEnd U, q ∈ cycles U ∧ q*q=q ∧
      ∃ t : (Maps U U).X (-1), q-x = (Maps U U).d (-1) t := by
  letI : IsAdicComplete (maxCoord k I) (zeroEnd U) :=
    complete ((homBasis U.frame U.frame).basis 0)
  letI := complete ((homBasis U.frame U.frame).basis (-1))
  have b : Newton.err x ∈ Newton.filtration (maxCoord k I) (zeroEnd U) 1 := by
    rw [Newton.filtration,pow_one]
    exact small
  obtain ⟨y,hq,he⟩ := Rules.lift (r:=rules U) (J:=maxCoord k I) hx h e b
  exact ⟨x+(rules U).δ y,hq,he,y,add_sub_cancel_left _ _⟩

#print axioms rules
#print axioms strict
end HigherReconstruction.PointRecovery.Projector
end
