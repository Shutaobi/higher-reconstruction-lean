import HigherReconstruction.HHBarCharPolyProduct
import HigherReconstruction.HHBarCharPolar

/-!
Turn the common centralizer description into an ordered exterior
expansion.  Each chosen letter independently splits off two summands,
and the coefficient operator loses precisely one integer degree.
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

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

abbrev lower (k : Type*) [Field k] (i : I) := delta (rise k i)

theorem wipe_lower (i j : I) (x : ordinary k I) :
    wipe k i (lower k j x) = lower k j (wipe k i x) := by
  have h : wipe k i (parity x) = parity (wipe k i x) := change_parity _ _
  rw [lower,delta_apply,map_sub,map_mul,map_mul,wipe_rise,h,delta_apply]

theorem lower_wt (i : I) (hx : wt n x) : wt (n-1) (lower k i x) := by
  rw [lower,delta_apply]
  refine degree.sub (rise_wt hx i) ?_
  rw [show n-1=n+(-1) by omega]
  exact (parity_wt n x hx).mul (axis_grade i)

omit [Fintype I] in
theorem lower_c (i j : I) (x : ordinary k I) :
    lower k i (c (P k I) j * x) =
      (if j=i then x else 0) - c (P k I) j * lower k i x := by
  rw [lower,rise,c,Car.lower_left,LinearMap.proj_apply,e]
  by_cases h : j = i
  · subst j; simp
  · rw [Pi.single_eq_of_ne h,zero_smul,if_neg h]

theorem lower_good (i : I) (hx : x ∈ good k T n) : lower k i x ∈ good k T (n-1) := by
  refine ⟨lower_wt i hx.1,?_⟩
  intro j hj
  obtain ⟨cj,wj⟩ := hx.2 j hj
  refine ⟨?_,by rw [wipe_lower,wj]⟩
  have he : lower k i (cut k j x) = -cut k j (lower k i x) :=
    Car.lower_cut (e (P k I) i) (LinearMap.proj j) x
  rw [cj,map_zero,zero_eq_neg] at he
  exact he

theorem c_good (T : Finset I) (i : I) : c (P k I) i ∈ good k T 1 := by
  refine ⟨c_wt i,?_⟩
  intro j _
  refine ⟨?_,change_take (eraseL k j) i⟩
  rw [cut,c,c,delta_apply,parity_contract,Point.negmul,sub_neg_eq_add,contract_anticommutes]

def body (k : Type*) [Field k] (T S : Finset I) (n : ℤ) : Submodule k (ordinary k I) where
  carrier := {x | x ∈ good k T n ∧ ∀ j ∈ S, lower k j x = 0}
  zero_mem' := ⟨(good k T n).zero_mem,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨xh,xe⟩ ⟨yh,ye⟩
    exact ⟨(good k T n).add_mem xh yh,fun j hj => by rw [map_add,xe j hj,ye j hj,add_zero]⟩
  smul_mem' := by
    rintro a x ⟨h,e⟩
    exact ⟨(space k T n).smul_mem a h,fun j hj => by rw [coeff_smul,map_smul,e j hj,smul_zero]⟩

theorem body_insert :
    x ∈ body k T (insert i S) n ↔ x ∈ body k T S n ∧ lower k i x = 0 := by
  change (x ∈ good k T n ∧ ∀ j ∈ insert i S, lower k j x = 0) ↔
    (x ∈ good k T n ∧ ∀ j ∈ S, lower k j x = 0) ∧ _
  simp only [Finset.forall_mem_insert]
  tauto

theorem body_mul (hx : x ∈ body k T S p) (hy : y ∈ body k T S q) :
    x*y ∈ body k T S (p+q) := by
  refine ⟨good_mul hx.1 hy.1,?_⟩
  intro j hj
  have a := hx.2 j hj
  have b := hy.2 j hj
  rw [lower,delta_mul,a,b,zero_mul,mul_zero,add_zero]

theorem body_lower (hx : x ∈ body k T S n) (i : I) : lower k i x ∈ body k T (insert i S) (n-1) := by
  rw [body_insert]
  refine ⟨⟨lower_good i hx.1,?_⟩,Car.lower_sq (e (P k I) i) x⟩
  intro j hj
  have h := hx.2 j hj
  rw [lower,lower,rise,rise,Car.lower_lower,h,map_zero,neg_zero]

theorem body_letter (hi : i ∉ S) (hx : x ∈ body k T (insert i S) (n-1)) :
    c (P k I) i * x ∈ body k T S n := by
  have hg := good_mul (c_good T i) hx.1
  rw [show 1+(n-1)=n by omega] at hg
  refine ⟨hg,?_⟩
  intro j hj
  have h : i ≠ j := by rintro rfl; exact hi hj
  rw [lower_c,if_neg h,hx.2 j (Finset.mem_insert_of_mem hj),mul_zero,sub_zero]

theorem no_letter (hi : i ∉ S) (hx : x ∈ body k T S n) :
    x - c (P k I) i * lower k i x ∈ body k T (insert i S) n := by
  rw [body_insert]
  have hg := body_lower hx i
  refine ⟨(body k T S n).sub_mem hx (body_letter hi hg),?_⟩
  rw [map_sub,lower_c,if_pos rfl,hg.2 i (Finset.mem_insert_self _ _),mul_zero,sub_zero,sub_self]

#print axioms body_lower
#print axioms body_mul
#print axioms no_letter
end Axis
end HigherReconstruction.Characteristic.K
