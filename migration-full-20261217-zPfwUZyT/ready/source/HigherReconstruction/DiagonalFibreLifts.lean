import HigherReconstruction.DiagonalTargetRetract
import HigherReconstruction.DiagonalFibreCorrected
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

theorem lift_closed (n : ℤ) (x : (Maps T (point hb)).X n)
    (hx : (Maps T (point hb)).d n x ∈ origin T (point hb) (n+1)) :
    ∃ y, (Maps T (point hb)).d n y = 0 ∧ y - x ∈ ker hb T n := by
  let C := Maps T (point hb)
  obtain ⟨z,hz,hk⟩ := (creation hb T).kernel_exact (homBasis T.frame (point hb).frame)
    (Finset.univ : Finset I).toList (Finset.nodup_toList _) n (C.d n x) (C.dd n x)
      (origin_le hb T _ hx)
  refine ⟨x-z,by rw [map_sub,hz,sub_self],?_⟩
  rw [sub_right_comm,sub_self,zero_sub]
  exact Submodule.neg_mem _ hk

omit [DecidableEq I] in
theorem lift_split (a : NullAt L) (d : B → ℤ) (x : ∀ i, (Maps L K).X (d i))
    (dx : ∀ i, (Maps L K).d _ (x i) = 0) (y : ∀ i, (Maps K L).X (-d i))
    (dy : ∀ i, (Maps K L).d _ (y i) ∈ origin K L _)
    (h : (Maps L L).X (-1))
    (e : (∑ i, product (neg_add_cancel (d i)) (x i) (y i)) - idMap L -
      (show (Maps L L).X 0 from (Maps L L).d (-1) h) ∈ origin L L 0) :
    Retracts L K := by
  let G := a.system d x dx
  have u : G.approximate Finset.univ (idMap L) := ⟨y,dy,h,e⟩
  obtain ⟨y',hy',r,hr⟩ := G.split (homBasis L.frame L.frame) (homBasis K.frame L.frame)
    (closed_id L) u
  exact ⟨B,inferInstance,d,x,y',dx,hy',r,hr⟩

#print axioms lift_closed
#print axioms lift_split
end HigherReconstruction.PointRecovery.Fibre
end
