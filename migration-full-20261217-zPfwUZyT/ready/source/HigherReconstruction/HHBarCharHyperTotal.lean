import HigherReconstruction.HHBarCharHyperProject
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

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

theorem congr_cut (s t : J → Bool) (S : Finset J) (h : ∀ j ∈ S, s j=t j) :
    B.cut s S=B.cut t S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [B.empty,B.empty]
  | insert i S m ih =>
    rw [B.cut_insert s m,B.cut_insert t m,h i (Finset.mem_insert_self _ _),
      ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))]

variable [DecidableEq J]
def swap (i : J) : Equiv.Perm (J → Bool) where
  toFun s j := if j=i then !(s j) else s j
  invFun s j := if j=i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j=i <;> simp [h]
  right_inv s := by funext j; by_cases h : j=i <;> simp [h]

def gate (S : Finset J) (s : J → Bool) : Prop := ∀ j, j ∉ S → s j = false

open scoped Classical in
def masked (S : Finset J) (s : J → Bool) : ordinary k I :=
  if gate S s then B.cut s S else 0

theorem gate_swap (S : Finset J) (i : J) (s : J → Bool) :
    gate (insert i S) (swap i s) ↔ gate (insert i S) s := by
  have u (j : J) (h : j ∉ insert i S) : swap i s j = s j := by
    have a : j ≠ i := by intro g;subst j;exact h (Finset.mem_insert_self _ _)
    exact if_neg a
  exact ⟨fun d j h => (u j h).symm.trans (d j h),fun d j h => (u j h).trans (d j h)⟩

theorem gate_more (S : Finset J) (i : J) (h : i ∉ S) (s : J → Bool) :
    gate S s ↔ s i=false ∧ gate (insert i S) s := by
  constructor
  · intro e
    exact ⟨e i h,fun j hj => e j (fun h => hj (Finset.mem_insert_of_mem h))⟩
  · rintro ⟨e,d⟩ j hj
    by_cases u : j=i
    · rwa [u]
    exact d j (by simp [u,hj])

theorem pairwise_mask (S : Finset J) (i : J) (h : i ∉ S) (s : J → Bool) :
    (if s i then 0 else B.masked (insert i S) s) +
    (if swap i s i then B.masked (insert i S) (swap i s) else 0) =
    B.masked S s := by
  classical
  have d : swap i s i = !(s i) := if_pos rfl
  have e : B.cut (swap i s) S = B.cut s S :=
    B.congr_cut _ _ S (fun j hj => if_neg (by rintro rfl;exact h hj))
  by_cases a : gate (insert i S) s
  · have c := (gate_swap S i s).mpr a
    cases u : s i
    · have g := (gate_more S i h s).mpr ⟨u,a⟩
      simp only [d,u,Bool.not_false,Bool.false_eq_true,if_false,if_true,masked,if_pos a,if_pos c,
        if_pos g,B.cut_insert s h,B.cut_insert _ h,e,←add_mul]
      rw [show chooseE k false (y i) (w i)+chooseE k true (y i) (w i)=1 from complete _ _ _,one_mul]
    · have g : ¬gate S s := fun p => by have := ((gate_more S i h s).mp p).1;rw [u] at this; contradiction
      simp [d,u,masked,g]
  · have c := mt (gate_swap S i s).mp a
    have g := mt (fun z => ((gate_more S i h s).mp z).2) a
    simp [masked,a,c,g]

variable [Fintype J]
theorem total_masked (S : Finset J) : ∑ s : J → Bool, B.masked S s = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [masked,if_pos (by intro _ _; rfl),B.empty]
    · intro s _ h
      rw [masked,if_neg (fun d => h (funext (fun i => d i (Finset.notMem_empty _))))]
    · simp
  | insert i S h ih =>
    let l := fun s : J → Bool => if s i then 0 else B.masked (insert i S) s
    let r := fun s : J → Bool => if s i then B.masked (insert i S) s else 0
    have he : (∑ s, r s) = ∑ s, r (swap i s) := (Equiv.sum_comp (swap i) r).symm
    calc
      _ = ∑ s, (l s+r s) := Finset.sum_congr rfl fun s _ => by cases u : s i <;> simp [l,r,u]
      _ = ∑ s, B.masked S s := by
        rw [Finset.sum_add_distrib,he,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => B.pairwise_mask S i h s
      _ = _ := ih

theorem total : ∑ s : J → Bool, B.project s = 1 := by
  have h : ∀ s : J → Bool, gate Finset.univ s := fun _ i a => False.elim (a (Finset.mem_univ i))
  simpa only [masked,if_pos (h _),project] using B.total_masked Finset.univ

#print axioms total
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
