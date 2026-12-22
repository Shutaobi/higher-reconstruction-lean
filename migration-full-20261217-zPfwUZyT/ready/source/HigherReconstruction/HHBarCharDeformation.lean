import HigherReconstruction.HHBarCharAxisOps

/-! Actual cubic twists in the Laurent exterior algebra. -/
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

abbrev slot (T : Finset I) : T → I := fun j => j.val


abbrev omitted0 (k : Type*) [Field k] (T : Finset I) (j : T) :
    Module.Dual (Periodic k) (I → Periodic k) := LinearMap.proj j.val

theorem include_mono (w : List T) : includeC k I (Point.mono (omitted0 k T) w) =
    Point.mono (omitted k (slot T)) w := by
  induction w with
  | nil => rw [Point.mono_nil,Point.mono_nil,map_one]
  | cons i w ih =>
    have e : includeC k I (contract (omitted0 k T i)) = contract (omitted k (slot T) i) :=
      change_take (residueSection k I) i.val
    rw [Point.mono_cons,Point.mono_cons,map_mul,e,ih]

theorem include_E {z : End k I} {m : ℕ} (hz : z ∈ Point.E (omitted0 k T) m) :
    includeC k I z ∈ Point.E (omitted k (slot T)) m := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,l,rfl⟩ := h
    rw [include_mono]
    exact Point.mono_mem _ _ l
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a z _ g => rw [includeC,change_smul]; exact Submodule.smul_mem _ _ g

/-- The slot inclusion is literally the chosen subset, so the
nilpotence exponent below is uniform across the entire family. -/
structure Omission (T : Finset I) (b : I → P k I) where
  ad : Adapted T b
  W : Cubic b (slot T)
  fixed : ∀ j ∈ T, wipe k j W.op = W.op

def deform (ad : Adapted T b) {z : End k I} (hz : z ∈ Point.E (omitted0 k T) 3)
    (hd : wt 1 z) : Omission T b :=
  ⟨ad,⟨fun j => ad.1 _ j.property,includeC k I z,include_E hz,includeC_wt hd⟩,
   fun j _ => wipe_include j z⟩

def parameter (I : Type*) (u : k) : Target k I := AddMonoidAlgebra.single 0 (MvPowerSeries.C u)

omit [DecidableEq I] [Fintype I] in
theorem parameter_wt (u : k) : Mono 0 (parameter I u) := Mono.single _ _ (by decide)

omit [Fintype I] in
theorem eraseL_parameter (i : I) (u : k) : eraseL k i (parameter I u) = parameter I u := by
  rw [parameter,eraseL_single,erase_C]

namespace Omission
variable (M : Omission T b) (s t : k)

abbrev df := mixed (M.W.T (parameter I t)) (M.W.T (parameter I s))

def adjust (t : k) (i : I) : ordinary k I :=
  parameter I t • Point.partialOp (e (P k I) i) M.W.op

theorem adjust_grade (i : I) : wt 0 (M.adjust t i) :=
  degree.scalar (parameter_wt t) (M.W.correction_grade i)

theorem adjust_E (i : I) : M.adjust t i ∈ Point.E (omitted k (slot T)) 2 :=
  Submodule.smul_mem _ _ (Point.partial_mem _ _ M.W.in_cube)

theorem adjust_nil (i : I) : (M.adjust t i)^(Fintype.card T/2+1) = 0 :=
  Point.nil _ (M.adjust_E t i) _ (by omega)

theorem wipe_adjust {j : I} (hj : j ∈ T) (i : I) :
    wipe k j (M.adjust t i) = M.adjust t i := by
  have e : wipe k j (parity M.W.op) = parity (wipe k j M.W.op) := change_parity _ _
  have w : wipe k j (rise k i) = rise k i := wipe_rise _ _
  have r := M.fixed j hj
  rw [adjust,Point.partialOp,delta_apply]
  change wipe k j (parameter I t • (rise k i * M.W.op - parity M.W.op * rise k i)) = _
  rw [show ∀ z, wipe k j (parameter I t • z) = parameter I t • wipe k j z from
      fun z => (change_smul _ _ _).trans (by rw [eraseL_parameter]; rfl),
    map_sub,map_mul,map_mul,e,w,r]

theorem cut_T {i : I} (hi : i ∈ T) : cut k i (M.W.T (parameter I t)) = 0 := by
  let j : T := ⟨i,hi⟩
  have h : delta (D b) (c (P k I) i) = 0 := omitted_closed (slot T) M.W.skipped j
  have h' : cut k i (D b) = 0 := by
    rw [delta_apply,c,parity_contract,Point.negmul,sub_neg_eq_add] at h
    rw [cut,delta_apply,D_odd,Point.negmul,sub_neg_eq_add,add_comm]
    exact h
  have g : cut k i M.W.op = 0 := Point.contract_closed (omitted k (slot T)) j M.W.in_cube
  rw [Cubic.T,map_add,map_smul,h',g,smul_zero,add_zero]

theorem cut_df {i : I} (hi : i ∈ T) (z : ordinary k I) :
    M.df s t (cut k i z) = -cut k i (M.df s t z) :=
  odd_swap (parity_contract _) (M.W.T_odd _) (M.W.T_odd _) (M.cut_T t hi) (M.cut_T s hi) z

theorem rise_df (i : I) (z : ordinary k I) :
    M.df s t (rise k i * z) = coord k i • z + M.adjust t i * z - rise k i * M.df s t z := by
  rw [df,rise,da,M.W.on_wedge,add_mul,scalar,Algebra.smul_def]
  rfl

variable [CharZero k]
theorem wipe_T {i : I} (hi : i ∈ T) : wipe k i (M.W.T (parameter I t)) =
    M.W.T (parameter I t) - coord k i • c (P k I) i := by
  have h : wipe k i (parameter I t • M.W.op) = parameter I t • M.W.op := by
    rw [wipe,change_smul,eraseL_parameter]
    exact congrArg (parameter I t • ·) (M.fixed i hi)
  rw [Cubic.T,map_add,h,wipe_D M.ad hi]
  abel

theorem fixed_df {i : I} (hi : i ∈ T) (z : ordinary k I)
    (hf : wipe k i z = z) (hc : cut k i z = 0) : wipe k i (M.df s t z) = M.df s t z := by
  rw [df,wipe_mixed (M.wipe_T t hi) (M.wipe_T s hi),hf,hc,smul_zero,sub_zero]

#print axioms adjust_nil
#print axioms cut_df
#print axioms fixed_df
#print axioms rise_df
end Omission
end Axis
end HigherReconstruction.Characteristic.K
