import HigherReconstruction.DiagonalTargetKernel
import HigherReconstruction.DiagonalTargetRow

/-!
# The target additive closure, without an assumed Koszul stabilization lemma

Split the identity into vacuum matrix units. Correct the incoming maps by
exactness of the augmented kernel; the resulting error vanishes modulo
the maximal ideal against the outgoing rows. Then use the given nulls on
the target to lift the outgoing rows, simultaneously with the homotopy.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ}
    {U V L K : Probe (R k I) p}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

open FormalDiagonalSubstitution CompletedDiagonalOperators CompletedDiagonalSpecialization
  CompletedDiagonalFormal DiagonalOrdinary DiagonalMixed DiagonalExterior ExteriorFiniteBasis
  DiagonalResidue DiagonalEnd
variable [Fintype I] {F : P k I} {b : I → P k I} (hb : Splits F b)
variable [DecidableEq I] (T : Probe (R k I) (curvature F))
open KoszulExteriorCone

theorem read_inc (i : T.frame.idx) (j : I) (x : Space k I) :
    (readRow hb T i).val (inc k j x) = 0 := by
  change (exteriorPiBasis (Target k I) I).repr (inc k j x) (vacuum (Fintype.card I)) •
    T.frame.b i = 0
  rw [aug_coord,inc,wedge_apply,map_mul,aug_ι,zero_mul,zero_smul]

theorem corrected_rows (hT : Minimal T) (hK : Minimal (point hb)) :
    ∃ f : ∀ i, (Maps T (point hb)).X (T.frame.w i),
      (∀ i, (Maps T (point hb)).d _ (f i) = 0) ∧
      (∑ i, product (neg_add_cancel (T.frame.w i)) (f i) (readRow hb T i)) - idMap T ∈
        origin T T 0 := by
  choose f hf hk using fun i => closed_lift hb T hT hK _ (insertRow hb T i)
  refine ⟨f,hf,?_⟩
  rw [← rows_id hb T,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  have h := ker_vanish hb T (readRow hb T i) (read_inc hb T i) _ (hk i)
  rwa [map_sub,LinearMap.sub_apply] at h

theorem target_retract (h : ∀ i, constantCoeff (b i) = 0) (hT : Minimal T) (a : NullAt T) :
    Retracts T (point hb) := by
  have hK := point_minimal hb h
  obtain ⟨f,hf,hr⟩ := corrected_rows hb T hT hK
  obtain ⟨g,hg,H,hH⟩ := split_lifts hT hK a T.frame.w f hf (readRow hb T) hr
  exact ⟨T.frame.idx,T.frame.finite,T.frame.w,f,g,hf,hg,H,hH⟩

#print axioms read_inc
#print axioms corrected_rows
#print axioms target_retract
end HigherReconstruction.PointRecovery
end
