import HigherReconstruction.HHBarCharResidualFields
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

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

variable {y w : J → I} {B : Blocks T b y w}
local notation "p₁" => e₁₂ k
local notation "p₂" => e₂₁ k
local notation "j₀" => (fun _ : J => false)

open Car

def FixedAll (y w : J → I) (x : ordinary k I) :=
  ∀ i, Fixed (e₁₂ k (y i) (w i)) (e₂₁ k (w i)) x

def Stage [DecidableEq J] (y w : J → I) (S : Finset J) (x : ordinary k I) :=
  ∀ i, if i ∈ S then Car.Corner (e₁₂ k (y i) (w i)) (e₂₁ k (w i)) x
    else Fixed (e₁₂ k (y i) (w i)) (e₂₁ k (w i)) x

theorem clean_delta {y : ordinary k I} (d : Anti x y) (hy : parity y = -y) : delta x y=0 := by
  rw [delta_apply,hy,Point.negmul,sub_neg_eq_add,d.show_eq]

variable (B) {j l : J}

include B in
theorem cross (h : l≠j) :
    Fixed (e₁₂ k (y l) (w l)) (e₂₁ k (w l)) (e₁₂ k (y j) (w j)) ∧
    Fixed (e₁₂ k (y l) (w l)) (e₂₁ k (w l)) (e₂₁ k (w j)) := by
  have A := Hyper.pair k (B.apart j j)
  exact ⟨⟨clean_delta (anti12_12 (B.apart l j) (B.apart j l)) A.cOdd,
    clean_delta (anti12_21 (y j) (B.inj.ne h)).sym A.cOdd⟩,
    ⟨clean_delta (anti12_21 (y l) (B.inj.ne h.symm)) A.aOdd,
    clean_delta (anti21_21 k _ _) A.aOdd⟩⟩

variable [DecidableEq J] {S : Finset J}

theorem start (x : ordinary k I) : Stage y w ∅ x ↔ FixedAll y w x := by
  simp only [Stage,Finset.notMem_empty,if_false,FixedAll]

include B
theorem advance (h : j∉S) (hx : Stage y w S x) :
    Stage y w (insert j S) (e₁₁ k (y j) (w j) * x) := by
  intro l
  have A := Hyper.pair k (B.apart j j)
  have e := hx l
  by_cases d : l=j
  · subst l
    rw [if_neg h] at e
    rw [if_pos (Finset.mem_insert_self _ _)]
    exact A.project e
  simp only [Finset.mem_insert,d,false_or]
  obtain ⟨c,a⟩ := cross B d
  by_cases u : l∈S
  · rw [if_pos u] at e ⊢
    exact other_project A c.1 a.1 e
  · rw [if_neg u] at e ⊢
    exact ⟨common_mul (common_mul c.1 a.1) e.1,common_mul (common_mul c.2 a.2) e.2⟩

theorem descend (h : j∉S) (hx : Stage y w (insert j S) x) :
    Stage y w S (Car.extend (e₁₂ k (y j) (w j)) (e₂₁ k (w j)) x) := by
  intro l
  have A := Hyper.pair k (B.apart j j)
  have e := hx l
  by_cases d : l=j
  · subst l
    rw [if_pos (Finset.mem_insert_self _ _)] at e
    rw [if_neg h]
    exact A.extension e
  simp only [Finset.mem_insert,d,false_or] at e
  obtain ⟨c,a⟩ := cross B d
  have Z := Hyper.pair k (B.apart l l)
  by_cases u : l∈S
  · rw [if_pos u] at e ⊢
    exact other_extension A Z a.1 c.2 e
  · rw [if_neg u] at e ⊢
    exact ⟨common_lift Z.cOdd c.1 a.1 e.1,common_lift Z.aOdd c.2 a.2 e.2⟩

theorem cut_stage (S : Finset J) (hx : FixedAll y w x) :
    Stage y w S (B.cut j₀ S * x) := by
  induction S using Finset.induction_on with
  | empty => rw [B.empty,one_mul,start];exact hx
  | @insert i S h ih =>
    rw [B.cut_insert _ h,mul_assoc]
    exact advance B h ih

theorem distinguish (S : Finset J) (hx : FixedAll y w x)
    {z : ordinary k I} (hz : FixedAll y w z) (e : B.cut j₀ S*x=B.cut j₀ S*z) :
    x=z := by
  induction S using Finset.induction_on with
  | empty => simpa only [B.empty,one_mul] using e
  | @insert i S h ih =>
    have a := cut_stage B S hx i
    have b := cut_stage B S hz i
    rw [if_neg h] at a b
    rw [B.cut_insert _ h,mul_assoc,mul_assoc] at e
    have A := Hyper.pair k (B.apart i i)
    apply ih
    exact (A.restore a).symm.trans
      ((congrArg (Car.extend _ _) e).trans (A.restore b))


theorem central (S : Finset J) (hx : FixedAll y w x) :
    B.cut j₀ S * x = x * B.cut j₀ S :=
  by
    induction S using Finset.induction_on with
    | empty => rw [B.empty,one_mul,mul_one]
    | @insert i S h ih =>
      have c : chooseE k false (y i) (w i) * x = x * chooseE k false (y i) (w i) :=
        (Hyper.pair k (B.apart i i)).fixed_eq (hx i)
      rw [B.cut_insert _ h,mul_assoc,ih,←mul_assoc,c,mul_assoc]

variable [Fintype J]

theorem final_stage (l : B.project j₀ * x = x) (r : x * B.project j₀ = x) :
    Stage y w Finset.univ x := by
  intro i
  rw [if_pos (Finset.mem_univ i)]
  have e : B.project j₀ = e₁₁ k (y i) (w i) * B.cut j₀ (Finset.univ.erase i) :=
    B.take_left _ i (Finset.mem_univ i)
  have f : B.project j₀ = B.cut j₀ (Finset.univ.erase i) * e₁₁ k (y i) (w i) :=
    B.take_right _ i (Finset.mem_univ i)
  have A := Hyper.pair k (B.apart i i)
  constructor
  · rw [←l,e,←mul_assoc,←mul_assoc,e₁₁,←mul_assoc,A.cc,zero_mul,zero_mul,zero_mul]
  · rw [←r,f,mul_assoc,mul_assoc,e₁₁,mul_assoc,A.aa,mul_zero,mul_zero,mul_zero]

#print axioms final_stage
#print axioms central
#print axioms distinguish
#print axioms descend


end Residual
end Axis
end HigherReconstruction.Characteristic.K
