import HigherReconstruction.HHBarCharGood
import HigherReconstruction.HHBarCharDeformation
import HigherReconstruction.HHBarCharStripFamily

/-! Plug the actual two-ended morphisms into coordinate elimination. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

namespace Omission
variable (M : Omission T b) (s t : k) {S : Finset I} {i : I}


theorem adjust_good (h : S ⊆ T) (i : I) : M.adjust t i ∈ good k S 0 := by
  refine ⟨M.adjust_grade t i,?_⟩
  intro j hj
  exact ⟨Point.contract_closed (omitted k (slot T)) (⟨j,h hj⟩ : T) (M.adjust_E t i),M.wipe_adjust t (h hj) i⟩

theorem left_good (h : S ⊆ T) (i : I) {x : ordinary k I} (hx : x ∈ good k S n) :
    M.adjust t i * x ∈ good k S n := by
  simpa only [zero_add] using good_mul (M.adjust_good t h i) hx

theorem left_iter (i : I) (r : ℕ) (z : ordinary k I) :
    (fun u => M.adjust t i * u)^[r] z = M.adjust t i ^ r * z := by
  induction r with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ r ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_assoc]

theorem df_wt {x : ordinary k I} (hx : wt n x) : wt (n+1) (M.df s t x) :=
  mixed_wt _ _ (M.W.T_grade _ (parameter_wt _)) (M.W.T_grade _ (parameter_wt _)) n x hx

variable [CharZero k]

theorem df_good (h : S ⊆ T) {x : ordinary k I} (hx : x ∈ good k S n) :
    M.df s t x ∈ good k S (n+1) := by
  refine ⟨M.df_wt s t hx.1,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  have he := M.cut_df s t (h hj) x
  rw [cj,map_zero,zero_eq_neg] at he
  exact ⟨he,M.fixed_df s t (h hj) x wj cj⟩

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem cut_sq (i : I) (z : ordinary k I) : cut k i (cut k i z) = 0 :=
  Axis.cc (LinearMap.proj i : Module.Dual (Target k I) (I → Target k I)) z

set_option maxHeartbeats 1300000 in
def data (hi : i ∈ T) : Strip.Axis (ordinary k I) where
  x := (LinearMap.lsmul (Target k I) (ordinary k I) (coord k i)).toAddMonoidHom
  N := (LinearMap.mulLeft (Target k I) (M.adjust t i)).toAddMonoidHom
  σ := (wipe k i).toAddMonoidHom
  reg := coord_reg i
  kill z := show wipe k i (coord k i • z) = 0 by
    rw [wipe,change_smul,eraseL_coord,if_pos rfl,zero_smul]
  comm z := (mul_smul_comm (coord k i) (M.adjust t i) z).symm
  const z h := show wipe k i (M.adjust t i * z) = M.adjust t i * z by
    rw [map_mul,M.wipe_adjust t hi i,show wipe k i z = z from h]
  nil := ⟨Fintype.card T/2+1,fun z => (M.left_iter t i (Fintype.card T/2+1) z).trans (by
    rw [M.adjust_nil,zero_mul])⟩
  c := (cut k i).toAddMonoidHom
  a := (LinearMap.mulLeft (Target k I) (rise k i)).toAddMonoidHom
  d := (M.df s t).toAddMonoidHom
  cc := cut_sq i
  ca z := by simpa only [if_pos rfl] using (cut_rise (k:=k) i i z)
  dd := M.W.mixed_sq (parameter I s) (parameter I t)
  dc := M.cut_df s t hi
  da := M.rise_df s t i
  stable := M.fixed_df s t hi
  cx z := map_smul (cut k i) (coord k i) z
  cσ z := (wipe_cut i i z).symm

theorem strip_one (h : S ⊆ T) (hi : i ∈ T) (hn : i ∉ S)
    {x : ordinary k I} (hx : x ∈ good k S n)
    (hd : M.df s t x ∈ good k (insert i S) (n+1)) :
    ∃ v ∈ good k ∅ (n-1), x - M.df s t v ∈ good k (insert i S) n := by
  obtain ⟨hc,hf⟩ := hd.2 i (Finset.mem_insert_self _ _)
  obtain ⟨v,hv,r,hr,cr,sr,e⟩ := (M.data s t hi).strip (good k S n) (good k S (n-1))
      (fun _ hz => M.left_good t h i hz)
      (fun _ hz => ⟨good_wipe i hz,wipe_idem i _⟩)
      (fun _ hz => good_division hn hz)
      (fun _ hz => good_rise hn hz)
      (fun _ hz => by simpa only [add_sub_cancel_right] using good_rise hn (good_cut i hz))
      _ hx hc hf
  refine ⟨v,good_mono (Finset.empty_subset S) hv,?_⟩
  rw [show x - M.df s t v = r from e,good_insert]
  exact ⟨hr,cr,sr⟩

theorem normal (x : ordinary k I) (hx : wt n x)
    (hd : M.df s t x ∈ good k T (n+1)) :
    ∃ v, wt (n-1) v ∧ x - M.df s t v ∈ good k T n := by
  obtain ⟨v,hv,e⟩ := Strip.reduce (T:=T) (M.df s t).toAddMonoidHom (M.W.mixed_sq _ _)
    (fun S => good k S n) (good k ∅ (n-1)) (fun S z => z ∈ good k S (n+1))
    (fun _ h _ hz => good_mono h hz)
    (fun _ _ hi hn h _ hz => M.strip_one s t h hi hn hz)
    x ⟨hx,by simp⟩ hd
  exact ⟨v,hv.1,e⟩

#print axioms data
#print axioms normal
end Omission
end Axis
end HigherReconstruction.Characteristic.K
