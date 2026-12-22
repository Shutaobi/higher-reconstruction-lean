import HigherReconstruction.HHBarCharAxisOps

/-!
Concrete reduced algebra on End(K), without a choice of normal form:
entries independent of the selected variables, and annihilated by the
graded commutator with each selected contraction.
-/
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

def good (k : Type*) [Field k] (S : Finset I) (n : ℤ) : AddSubgroup (ordinary k I) where
  carrier := {z | wt n z ∧ ∀ i ∈ S, cut k i z = 0 ∧ wipe k i z = z}
  zero_mem' := ⟨(rows k I n).zero_mem,fun i _ => ⟨map_zero _,map_zero _⟩⟩
  add_mem' := by
    rintro x y ⟨hx,ax⟩ ⟨hy,ay⟩
    refine ⟨degree.add hx hy,?_⟩
    intro i hi
    simp only [map_add,(ax i hi).1,(ay i hi).1,(ax i hi).2,(ay i hi).2,add_zero, and_self]
  neg_mem' := by
    rintro x ⟨hx,ax⟩
    refine ⟨degree.neg hx,?_⟩
    intro i hi
    simp only [map_neg,(ax i hi).1,(ax i hi).2,neg_zero,and_self]

variable {S : Finset I} {x y : ordinary k I}

theorem good_insert {i : I} : x ∈ good k (insert i S) n ↔
    x ∈ good k S n ∧ cut k i x = 0 ∧ wipe k i x = x := by
  change (wt n x ∧ ∀ j ∈ insert i S, cut k j x = 0 ∧ wipe k j x = x) ↔ (wt n x ∧ ∀ j ∈ S, cut k j x = 0 ∧ wipe k j x = x) ∧ _
  simp only [Finset.forall_mem_insert]
  tauto

theorem good_mono (h : S ⊆ T) (hx : x ∈ good k T n) : x ∈ good k S n :=
  ⟨hx.1,fun _ hj => hx.2 _ (h hj)⟩

theorem good_mul {m : ℤ} (hx : x ∈ good k S n) (hy : y ∈ good k S m) :
    x*y ∈ good k S (n+m) := by
  refine ⟨degree.mul hx.1 hy.1,?_⟩
  intro i hi
  obtain ⟨cx,wx⟩ := hx.2 i hi
  obtain ⟨cy,wy⟩ := hy.2 i hi
  refine ⟨?_,by rw [map_mul,wx,wy]⟩
  rw [cut,delta_mul,cx,cy,zero_mul,mul_zero,add_zero]

theorem good_wipe (i : I) (hx : x ∈ good k S n) : wipe k i x ∈ good k S n := by
  refine ⟨wipe_wt _ hx.1,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  exact ⟨by rw [← wipe_cut,cj,map_zero],by rw [commute,wj]⟩

theorem good_cut (i : I) (hx : x ∈ good k S n) : cut k i x ∈ good k S (n+1) := by
  refine ⟨cut_wt hx.1 _,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  exact ⟨by rw [cut_cut,cj,map_zero,neg_zero],by rw [wipe_cut,wj]⟩

theorem good_rise {i : I} (hi : i ∉ S) (hx : x ∈ good k S n) :
    rise k i * x ∈ good k S (n-1) := by
  refine ⟨rise_wt hx.1 _,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  have h : j ≠ i := by rintro rfl; exact hi hj
  exact ⟨by rw [cut_rise,if_neg h,cj,mul_zero,sub_zero],by rw [map_mul,wipe_rise,wj]⟩

theorem good_divisor {i : I} (hi : i ∉ S) (hx : coord k i • x ∈ good k S n) :
    x ∈ good k S n := by
  refine ⟨coord_wt _ hx.1,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  have h : i ≠ j := by rintro rfl; exact hi hj
  rw [map_smul] at cj
  rw [wipe,change_smul,eraseL_coord,if_neg h] at wj
  exact ⟨coord_reg i _ cj,coord_inj i wj⟩

theorem good_division {i : I} (hi : i ∉ S) (hx : x ∈ good k S n) :
    ∃ u ∈ good k S n, coord k i • u = x - wipe k i x := by
  obtain ⟨u,e⟩ := division i x
  exact ⟨u,good_divisor hi (by rw [e]; exact (good k S n).sub_mem hx (good_wipe _ hx)),e⟩

#print axioms good_mul
#print axioms good_division
end Axis
end HigherReconstruction.Characteristic.K
