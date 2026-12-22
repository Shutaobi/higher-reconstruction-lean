import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveTowerCapPrepend31
import HigherReconstruction.DiagonalTowerComplex

/-! The finite ordinary cap is put in the existing integer cochain,
with the same incoming and outgoing maps at all nonnegative terms. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExtTest
open DiagonalTower
universe u
variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
variable {Q : Object A} {n : ℕ} (T : ActualInjectiveTowerCap31 k Q n)

theorem actualInjectiveTowerCapD_sq31 (j : ℕ) (x : (T.term j).V) :
    T.d (j+1) (T.d j x) = 0 := by
  have h : T.d j x ∈ LinearMap.ker (T.d (j+1)) := by
    rw [LinearMap.exact_iff.mp (T.step_exact j)]
    exact ⟨x, rfl⟩
  exact (show T.d j x ∈ LinearMap.ker (T.d (j+1)) ↔
    T.d (j+1) (T.d j x) = 0 from LinearMap.mem_ker).mp h

def actualInjectiveTowerCapIntObject31 : ℤ → Object A
  | .ofNat j => T.term j
  | .negSucc _ => actualInjectiveTowerZeroObject31 A

def actualInjectiveTowerCapIntD31 (i : ℤ) :
    (actualInjectiveTowerCapIntObject31 k T i).V →ₗ[A]
      (actualInjectiveTowerCapIntObject31 k T (i+1)).V := by
  cases i with
  | ofNat j => exact T.d j
  | negSucc _ => exact 0

def actualInjectiveTowerCapCochain31 : Cochain.{u,u} A where
  X i := (actualInjectiveTowerCapIntObject31 k T i).V
  group i := (actualInjectiveTowerCapIntObject31 k T i).add
  module i := (actualInjectiveTowerCapIntObject31 k T i).mod
  d := actualInjectiveTowerCapIntD31 k T
  dd i x := by
    cases i with
    | ofNat j => exact actualInjectiveTowerCapD_sq31 k T j x
    | negSucc j =>
      change actualInjectiveTowerCapIntD31 k T (Int.negSucc j+1) 0 = 0
      exact map_zero _

def actualInjectiveTowerCapCochainAug31 : Q.V →ₗ[A] (actualInjectiveTowerCapCochain31 k T).X 0 :=
  T.aug

theorem actualInjectiveTowerCapCochain_augExact31 :
    Function.Exact (actualInjectiveTowerCapCochainAug31 k T) ((actualInjectiveTowerCapCochain31 k T).d 0) :=
  T.aug_exact

theorem actualInjectiveTowerCapCochain_succExact31 (j : ℕ) :
    Function.Exact ((actualInjectiveTowerCapCochain31 k T).d (Int.ofNat j))
      ((actualInjectiveTowerCapCochain31 k T).d (Int.ofNat j+1)) :=
  T.step_exact j

theorem actualInjectiveTowerCapCochain_moduleInjective31 (i : ℤ) :
    Module.Injective A ((actualInjectiveTowerCapCochain31 k T).X i) := by
  cases i with
  | ofNat j => exact T.inj j
  | negSucc _ => exact actualInjectiveTowerZeroObject_injective31 A

theorem actualInjectiveTowerCapCochain_negative31 (j : ℕ) :
    Subsingleton ((actualInjectiveTowerCapCochain31 k T).X (Int.negSucc j)) :=
  actualInjectiveTowerZeroObject_subsingleton31 A

theorem actualInjectiveTowerCapCochain_above31 (j : ℕ) (hj : n < j) :
    Subsingleton ((actualInjectiveTowerCapCochain31 k T).X (Int.ofNat j)) :=
  T.zero_above j hj

#print axioms actualInjectiveTowerCapCochain31
#print axioms actualInjectiveTowerCapCochain_augExact31
#print axioms actualInjectiveTowerCapCochain_succExact31
#print axioms actualInjectiveTowerCapCochain_moduleInjective31
#print axioms actualInjectiveTowerCapCochain_above31
end HigherReconstruction.FiniteQuotient.ExtTest
