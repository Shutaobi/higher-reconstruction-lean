import HigherReconstruction.HHBarCharResidualLetter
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

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}
theorem adj_adj (i j : I) (x : ordinary k I) :
    adj k g i (adj k g j x) = -adj k g j (adj k g i x) :=
  Car.anticomm _ _ _ _ x
def clean (k : Type*) [Field k] (g : I → Option I) (S : Finset I) (n : ℤ) : AddSubgroup (ordinary k I) where
  carrier := {z | wt n z ∧ ∀ i ∈ S, adj k g i z = 0 ∧ wipe k i z = z}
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



theorem clean_insert {i : I} : x ∈ clean k g (insert i S) n ↔
    x ∈ clean k g S n ∧ adj k g i x = 0 ∧ wipe k i x = x := by
  change (wt n x ∧ ∀ j ∈ insert i S, adj k g j x = 0 ∧ wipe k j x = x) ↔ (wt n x ∧ ∀ j ∈ S, adj k g j x = 0 ∧ wipe k j x = x) ∧ _
  simp only [Finset.forall_mem_insert]
  tauto

theorem clean_mono (h : S ⊆ T) (hx : x ∈ clean k g T n) : x ∈ clean k g S n :=
  ⟨hx.1,fun _ hj => hx.2 _ (h hj)⟩

theorem clean_mul {m : ℤ} (hx : x ∈ clean k g S n) (hy : y ∈ clean k g S m) :
    x*y ∈ clean k g S (n+m) := by
  refine ⟨degree.mul hx.1 hy.1,?_⟩
  intro i hi
  obtain ⟨cx,wx⟩ := hx.2 i hi
  obtain ⟨cy,wy⟩ := hy.2 i hi
  refine ⟨?_,by rw [map_mul,wx,wy]⟩
  rw [adj,delta_mul,cx,cy,zero_mul,mul_zero,add_zero]

theorem clean_wipe (i : I) (hx : x ∈ clean k g S n) : wipe k i x ∈ clean k g S n := by
  refine ⟨wipe_wt _ hx.1,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  exact ⟨by rw [← wipe_adj,cj,map_zero],by rw [commute,wj]⟩

theorem clean_adj (i : I) (hx : x ∈ clean k g S n) : adj k g i x ∈ clean k g S (n+1) := by
  refine ⟨adj_wt g _ hx.1,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  exact ⟨by rw [adj_adj,cj,map_zero,neg_zero],by rw [wipe_adj,wj]⟩

theorem clean_rise {i : I} (hi : i ∉ S) (hx : x ∈ clean k g S n) :
    rise k i * x ∈ clean k g S (n-1) := by
  refine ⟨rise_wt hx.1 _,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  have h : j ≠ i := by rintro rfl; exact hi hj
  exact ⟨by rw [adj_rise,if_neg h,cj,mul_zero,sub_zero],by rw [map_mul,wipe_rise,wj]⟩

theorem clean_divisor {i : I} (hi : i ∉ S) (hx : coord k i • x ∈ clean k g S n) :
    x ∈ clean k g S n := by
  refine ⟨coord_wt _ hx.1,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  have h : i ≠ j := by rintro rfl; exact hi hj
  rw [map_smul] at cj
  rw [wipe,change_smul,eraseL_coord,if_neg h] at wj
  exact ⟨coord_reg i _ cj,coord_inj i wj⟩

theorem clean_division {i : I} (hi : i ∉ S) (hx : x ∈ clean k g S n) :
    ∃ u ∈ clean k g S n, coord k i • u = x - wipe k i x := by
  obtain ⟨u,e⟩ := division i x
  exact ⟨u,clean_divisor hi (by rw [e]; exact (clean k g S n).sub_mem hx (clean_wipe _ hx)),e⟩

#print axioms clean_mul
#print axioms clean_division


/-- Coefficient test, with no Hochschild/cohomological hypothesis.
`g i = some j` records a summand Xᵢ of bⱼ. -/
def Polarized (g : I → Option I) (T : Finset I) (b : I → P k I) : Prop :=
  ∀ i ∈ T, ∀ j, erase {i} (b j) = b j - (if g i = some j then X i else 0)

theorem jet_axis (o : Option I) (j : I) :
    coord k i * jet k o j =
      AddMonoidAlgebra.single 1 (if o = some j then (X i : P k I) else 0) := by
  cases o with
  | none => simp [jet]
  | some l =>
    by_cases h : j=l
    · subst l
      simp only [jet,Pi.smul_apply,e,Pi.single_eq_same,smul_eq_mul,mul_one,if_true,
        coord,uPow,AddMonoidAlgebra.single_mul_single,zero_add]
    · simp [jet,e,Ne.symm h]

namespace Polarized
variable (A : Polarized g T b)
include A

theorem column_change (hi : i ∈ T) :
    (fun j => eraseL k i (column b j)) = column b - coord k i • jet k (g i) := by
  funext j
  rw [column,eraseL_single,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,jet_axis,A i hi j]
  exact Finsupp.single_sub _ _ _

theorem change (hi : i ∈ T) :
    wipe k i (D b) = D b - coord k i • letter k g i := by
  rw [wipe,D_eq,row,change_factorization,A.column_change hi,wipe_row,
    letter,factorization,factorization,factorization,map_sub,map_sub,map_smul,map_smul,smul_add,row]
  abel

theorem stable (hi : i ∈ T) (x : ordinary k I) (w : wipe k i x=x)
    (h : adj k g i x=0) : wipe k i (delta (D b) x) = delta (D b) x := by
  have e : wipe k i (parity x) = parity x := (change_parity _ _).trans (congrArg parity w)
  rw [adj,delta_apply,sub_eq_zero] at h
  rw [delta_apply,map_sub,map_mul,map_mul,A.change hi,w,e,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,h]
  abel

end Polarized

#print axioms Polarized.change
#print axioms Polarized.stable


end Residual
end Axis
end HigherReconstruction.Characteristic.K
