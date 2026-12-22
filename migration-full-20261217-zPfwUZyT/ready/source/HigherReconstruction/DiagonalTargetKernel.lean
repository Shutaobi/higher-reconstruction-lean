import HigherReconstruction.DiagonalTargetCreation

/-!
# Closed lifts with prescribed vacuum restriction, for the actual point K′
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

abbrev ker (n : ℤ) := (creation hb T).kernel (Finset.univ : Finset I).toList n

theorem origin_le (n : ℤ) : origin T (point hb) n ≤ ker hb T n := by
  intro x hx
  unfold ker DiagonalCreation.Data.kernel
  rw [Finset.toList_toFinset]
  induction (Finset.univ : Finset I).toList with
  | nil => exact hx
  | cons j l ih => exact (creation hb T).mem_next _ _ _ _ ih

theorem closed_lift (hT : Minimal T) (hK : Minimal (point hb)) (n : ℤ)
    (x : (Maps T (point hb)).X n) :
    ∃ y, (Maps T (point hb)).d n y = 0 ∧ y - x ∈ ker hb T n := by
  let C := Maps T (point hb)
  obtain ⟨z,hz,hk⟩ := (creation hb T).kernel_exact (homBasis T.frame (point hb).frame)
    (Finset.univ : Finset I).toList (Finset.nodup_toList _) n (C.d n x) (C.dd n x)
      (origin_le hb T _ (minimal_d hT hK x))
  refine ⟨x-z,by rw [map_sub,hz,sub_self],?_⟩
  rw [sub_right_comm,sub_self,zero_sub]
  exact Submodule.neg_mem _ hk

theorem ker_vanish (g : (Maps (point hb) T).X (-n))
    (hg : ∀ i : I, ∀ x, g.val (inc k i x) = 0)
    (x : (Maps T (point hb)).X n) (hx : x ∈ ker hb T n) :
    product (neg_add_cancel n) x g ∈ origin T T 0 := by
  let Q := (product (U:=T) (V:=point hb) (L:=T) (neg_add_cancel n)).flip g
  change Q x ∈ _
  unfold ker DiagonalCreation.Data.kernel at hx
  rw [Finset.toList_toFinset] at hx
  revert hx
  induction (Finset.univ : Finset I).toList generalizing x with
  | nil => exact fun hx => cut_map Q Finset.univ 0 hx
  | cons j l ih =>
    intro hx
    obtain ⟨w,hw⟩ := ((creation hb T).cons_iff _ _ _ _ _).mp hx
    have h := ih _ hw
    have he : Q ((creation hb T).H j n w) = 0 :=
      Subtype.ext (LinearMap.ext fun a => hg j (w.val a))
    rw [map_sub,he,sub_zero] at h
    exact h

#print axioms closed_lift
#print axioms ker_vanish
end HigherReconstruction.PointRecovery
end
