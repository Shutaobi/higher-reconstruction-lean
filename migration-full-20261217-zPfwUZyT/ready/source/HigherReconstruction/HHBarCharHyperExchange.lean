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

/-! Matrix units with a *fixed* order of the off-diagonal
factors. Inverting a product reverses that order; distinct odd
generators are not silently interchanged. -/
def trans (k : Type*) [Field k] (a r : I) : Bool → Bool → ordinary k I
  | false,false => e₁₁ k a r
  | false,true => e₁₂ k a r
  | true,false => e₂₁ k r
  | true,true => e₂₂ k a r

def shift : Bool → Bool → ℤ
  | false,true => 1
  | true,false => -1
  | _,_ => 0

theorem opposite (u v : Bool) : shift u v + shift v u = 0 := by
  cases u <;> cases v <;> decide

theorem inverse (k : Type*) [Field k] (h : a ≠ r) (u v : Bool) :
    trans k a r u v * trans k a r v u = chooseE k u a r := by
  cases u <;> cases v
  · exact idempotent k h false
  · rfl
  · rfl
  · exact idempotent k h true


namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

include B in
theorem step (u v : Bool) (i : J) :
    trans k (y i) (w i) u v ∈ good k T (shift u v) ∧
      delta (D b) (trans k (y i) (w i) u v) = 0 := by
  cases u <;> cases v
  · exact B.entry (fun _ => false) i
  · exact ⟨good12 k _ (B.off i),closed12 (B.col i)⟩
  · exact ⟨good21 k _ _,closed21 (B.zero i)⟩
  · exact B.entry (fun _ => true) i

include B in
theorem step_commute (q u v : Bool) {i j : J} (h : i ≠ j) :
    Commute (chooseE k q (y i) (w i)) (trans k (y j) (w j) u v) := by
  have a := B.apart i j
  have d := B.apart j i
  have e := B.inj.ne h.symm
  cases u <;> cases v
  · exact chooser k q false a d e
  · exact chooser12 k q a d e
  · exact chooser21 k q _ e
  · exact chooser k q true a d e

theorem open_step (s : J → Bool) (S : Finset J) (u v : Bool) {i : J} (h : i ∉ S) :
    Commute (B.cut s S) (trans k (y i) (w i) u v) :=
  (Finset.noncommProd_commute S _ _ _ fun j hj =>
    (B.step_commute (s j) u v (show j ≠ i from fun e => h (e ▸ hj))).symm).symm

theorem exchange (s t : J → Bool) (S : Finset J) :
    ∃ (n m : ℤ) (x z : ordinary k I), n+m=0 ∧ x ∈ good k T n ∧ z ∈ good k T m ∧
      delta (D b) x=0 ∧ delta (D b) z=0 ∧ x*z=B.cut s S ∧ z*x=B.cut t S ∧
      ∀ i ∉ S, ∀ q : Bool, Commute (chooseE k q (y i) (w i)) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have d : delta (D b) 1 = 0 := by rw [delta_apply,map_one,mul_one,one_mul,sub_self]
    rw [B.empty,B.empty]
    exact ⟨0,0,1,1,rfl,good_one _,good_one _,d,d,one_mul _,one_mul _,fun _ _ _ => Commute.one_right _⟩
  | insert i S hi ih =>
    obtain ⟨n,m,x,z,nm,a,c,d,e,f,g,l⟩ := ih
    let A := trans k (y i) (w i) (s i) (t i)
    let C := trans k (y i) (w i) (t i) (s i)
    have hA := B.step (s i) (t i) i
    have hC := B.step (t i) (s i) i
    refine ⟨shift (s i) (t i)+n,m+shift (t i) (s i),A*x,z*C,
      by have := opposite (s i) (t i);omega,good_mul hA.1 a,good_mul c hC.1,?_,?_,?_,?_,?_⟩
    · rw [delta_mul,d,mul_zero,add_zero,show delta (D b) A=0 from hA.2,zero_mul]
    · rw [delta_mul,e,zero_mul,zero_add,show delta (D b) C=0 from hC.2,mul_zero]
    · rw [mul_assoc,← mul_assoc x,f, (B.open_step s S (t i) (s i) hi).eq,
        ← mul_assoc,inverse k (B.apart i i),B.cut_insert s hi]
    · rw [mul_assoc,← mul_assoc C,inverse k (B.apart i i),← mul_assoc,←(l i hi (t i)).eq,
        mul_assoc,g,B.cut_insert t hi]
    · intro j hj q
      have h : j ≠ i := by intro e;subst j;exact hj (Finset.mem_insert_self _ _)
      have h' : j ∉ S := fun e => hj (Finset.mem_insert_of_mem e)
      exact (l j h' q).mul_right (B.step_commute q _ _ h)

#print axioms exchange
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
