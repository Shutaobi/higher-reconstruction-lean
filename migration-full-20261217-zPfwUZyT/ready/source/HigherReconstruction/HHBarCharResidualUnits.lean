import HigherReconstruction.HHBarCharResidualLayout
import HigherReconstruction.HHBarCharResidualPattern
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

theorem jet_read (k : Type*) [Field k] (o : Option I) (i : I) :
    jet k o i = if o = some i then uPow k I 1 else 0 := by
  cases o with
  | none => simp [jet]
  | some j =>
    by_cases h : i=j
    · subst j; simp [jet,e]
    · simp [jet,e,Ne.symm h]

theorem adj_take (k : Type*) [Field k] (g : I → Option I) (i j : I) :
    adj k g i (c (P k I) j) =
      CompletedDiagonalOperators.scalar (if g i = some j then uPow k I 1 else 0) := by
  rw [adj,letter,c,delta_contract,LinearMap.proj_apply,jet_read]

theorem adj_raise (k : Type*) [Field k] (g : I → Option I) (i j : I) :
    adj k g i (rise k j) =
      CompletedDiagonalOperators.scalar (if i=j then (1 : Target k I) else 0) := by
  rw [adj,letter,rise,delta_wedge,LinearMap.proj_apply,e]
  by_cases h : i=j
  · subst i; rw [Pi.single_eq_same,if_pos rfl]
  · rw [Pi.single_eq_of_ne h,if_neg h]

theorem adj_12 (h : g i = some a ↔ i=r) :
    adj k g i (e₁₂ k a r) = 0 := by
  rw [e₁₂,map_sub,map_smul,adj_take,adj_raise]
  by_cases e : i=r
  · rw [if_pos (h.mpr e),if_pos e,CompletedDiagonalOperators.scalar,
      CompletedDiagonalOperators.scalar,map_one,Algebra.algebraMap_eq_smul_one,sub_self]
  · rw [if_neg (mt h.mp e),if_neg e,CompletedDiagonalOperators.scalar,
      map_zero,smul_zero,sub_self]

theorem adj_21 (h : g i ≠ some r) : adj k g i (e₂₁ k r) = 0 := by
  rw [e₂₁,map_smul,map_neg,adj_take,if_neg h,CompletedDiagonalOperators.scalar,
      map_zero,neg_zero,smul_zero]

theorem wipe_12 (i a r : I) : wipe k i (e₁₂ k a r)=e₁₂ k a r := by
  rw [e₁₂,map_sub,c_wipe,wipe,change_smul,
      show eraseL k i (uPow k I 1) = uPow k I 1 by rw [uPow,eraseL_single,map_one],
      show changeRing I (eraseL k i) (rise k r) = rise k r from wipe_rise _ _]

variable {y w : J → I} {o : Option I}

variable [Fintype J] {B : Blocks T b y w}
abbrev thin (k : Type*) [Field k] (y w : J → I) (o : Option I) (n : ℤ) :=
  clean k (dual y w o) (axes y w o) n

namespace Layout
variable (L : Layout B o)
include L

theorem left (j : J) : e₁₂ k (y j) (w j) ∈ thin k y w o 1 := by
  refine ⟨(good12 _ _ (B.off j)).1,fun i _ => ?_⟩
  exact ⟨adj_12 (L.dual_left _ _),wipe_12 _ _ _⟩

theorem right (j : J) : e₂₁ k (w j) ∈ thin k y w o (-1) := by
  refine ⟨(good21 _ T _).1,fun i _ => ?_⟩
  exact ⟨adj_21 (L.dual_right _ _),((good21 k {i} (w j)).2 i (Finset.mem_singleton_self _)).2⟩

theorem clean_E (j : J) : e₁₁ k (y j) (w j) ∈ thin k y w o 0 :=
  clean_mul (L.left j) (L.right j)

theorem clean_project (S : Finset J) :
    B.cut (fun _ => false) S ∈ thin k y w o 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [B.empty]
    refine ⟨(good_one (k:=k) (I:=I) T).1,fun i _ => ?_⟩
    exact ⟨by rw [adj,delta_apply,map_one,mul_one,one_mul,sub_self],map_one _⟩
  | @insert i S h ih =>
    rw [B.cut_insert _ h]
    exact clean_mul (L.clean_E i) ih

#print axioms clean_project
end Layout


variable {y w : J → I} {o : Option I}

variable [Fintype J] {B : Blocks T b y w}

namespace Layout
variable (L : Layout B o)
include L

theorem recover_one (j : J) (hx : x ∈ thin k y w o n) :
    Car.extend (e₁₂ k (y j) (w j)) (e₂₁ k (w j)) x ∈ thin k y w o n := by
  have h : parity x ∈ thin k y w o n := by
    rw [parity_twist _ _ hx.1,DiagonalWeights.twist]
    split
    · exact hx
    · exact (thin k y w o n).neg_mem hx
  have c := clean_mul (clean_mul (L.right j) h) (L.left j)
  rw [show (-1:ℤ)+n+1=n by omega] at c
  exact (thin k y w o n).add_mem hx c

theorem restore [DecidableEq J] (S : Finset J)
    (hx : x ∈ thin k y w o n) (c : Stage y w S x) :
    ∃ z ∈ thin k y w o n, FixedAll y w z ∧ B.cut (fun _ => false) S * z = x := by
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨x,hx,(start _).mp c,by rw [B.empty,one_mul]⟩
  | @insert j S h ih =>
    obtain ⟨z,hz,f,e⟩ := ih (L.recover_one j hx) (descend B h c)
    refine ⟨z,hz,f,?_⟩
    have a := c j
    rw [if_pos (Finset.mem_insert_self _ _)] at a
    rw [B.cut_insert _ h,mul_assoc,e]
    exact (Hyper.pair k (B.apart j j)).project_extension a

theorem onto (hx : x ∈ thin k y w o n)
    (l : B.project (fun _ => false) * x = x)
    (r : x * B.project (fun _ => false) = x) :
    ∃ z ∈ thin k y w o n, FixedAll y w z ∧ B.project (fun _ => false) * z = x := by
  classical
  exact L.restore Finset.univ hx (final_stage B l r)

#print axioms onto
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
