import HigherReconstruction.DiagonalFibreLifts
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

open FormalDiagonalSubstitution CompletedDiagonalOperators CompletedDiagonalSpecialization
  CompletedDiagonalFormal DiagonalOrdinary DiagonalMixed DiagonalExterior ExteriorFiniteBasis
  DiagonalResidue DiagonalEnd KoszulExteriorCone
variable [Fintype I] {F : P k I} {b : I → P k I} (hb : Splits F b)
variable [DecidableEq I] (T : Probe (R k I) (curvature F))

/-- The corrected incoming rows have closed lifts; the outgoing
vacuum rows kill the whole augmented correction modulo the origin. -/
theorem arbitrary_retract (P : Corrector T) (hK : Minimal (point hb)) (a : NullAt T) :
    Retracts T (point hb) := by
  let d := T.frame.w
  let x := fun i => P.pre (insertRow hb T i)
  let y := fun i => P.post (readRow hb T i)
  choose f hf hk using fun i => lift_closed hb T (d i) (x i)
    (P.before hK (insertRow hb T i))
  have r := P.sandwich d (insertRow hb T) (readRow hb T) (rows_id hb T)
  refine lift_split a d f hf y (fun i => P.after hK _) P.H ?_
  have s : (∑ i, product (neg_add_cancel (d i)) (x i) (y i)) - idMap T =
      (Maps T T).d (-1) P.H := r
  rw [← s,sub_sub_sub_cancel_right,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  have h : ∀ j z, (y i).val (inc k j z) = 0 := by
    intro j z
    change P.P.val ((readRow hb T i).val (inc k j z)) = 0
    rw [read_inc,map_zero]
  have t := ker_vanish hb T (y i) h _ (hk i)
  rwa [map_sub,LinearMap.sub_apply] at t

/-- No minimal representative is required. -/
theorem retract (h : ∀ i, constantCoeff (b i) = 0) (a : NullAt T) :
    Retracts T (point hb) := by
  have hF : constantCoeff F = 0 := by
    rw [← hb,map_sum]
    simp
  obtain ⟨P⟩ := corrected hF T
  exact arbitrary_retract hb T P (point_minimal hb h) a

#print axioms arbitrary_retract
#print axioms retract
end HigherReconstruction.PointRecovery.Fibre
end
