import HigherReconstruction.OddRoofDRMultilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Module

/-! Ordered positive-length blocks with actual multilinear Taylor coefficients. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
namespace Shift
namespace Homogeneous
namespace Bang

section Split
variable {A : Type*} {B : A → Type*} {D : (Σ a, B a) → Type*}

private theorem same_edit [DecidableEq (Σ a, B a)] (x : ∀ t, D t)
    (j : A) [DecidableEq (B j)] (i : B j) (v : D ⟨j,i⟩) :
    (fun t : B j => Function.update x ⟨j,i⟩ v ⟨j,t⟩) =
      Function.update (fun t : B j => x ⟨j,t⟩) i v := by
  funext t
  by_cases h : t=i
  · subst t
    simp
  have ne : (⟨j,t⟩ : Σ a, B a) ≠ ⟨j,i⟩ := fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  simp [Function.update_of_ne h,Function.update_of_ne ne]

private theorem other_edit [DecidableEq (Σ a, B a)] (x : ∀ t, D t)
    (j j' : A) (i : B j) (v : D ⟨j,i⟩) (h : j'≠j) :
    (fun t : B j' => Function.update x ⟨j,i⟩ v ⟨j',t⟩) =
      fun t : B j' => x ⟨j',t⟩ := by
  funext t
  apply Function.update_of_ne
  intro e
  exact h (congrArg Sigma.fst e)

end Split

variable {m : ℕ} (a : Fin m → ℕ)
abbrev Cell := Σ j : Fin m, Fin (a j)
variable (degree rate : Cell a → ℤ)

abbrev Input (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (s : Cell a) :=
  ↥(Weight.space k I W (degree s + 1) (rate s))

def totalD (j : Fin m) : ℤ := ∑ t : Fin (a j), degree ⟨j,t⟩
def totalR (j : Fin m) : ℤ := ∑ t : Fin (a j), rate ⟨j,t⟩

abbrev Output (P : Palette k I) (W : ℕ) (j : Fin m) :=
  ↥(tail P .even (W:ℤ) (totalR a rate j) (totalD a degree j+1))

variable (T : Series P W) (hr : ∀ t, 1 ≤ rate t)

omit [CharZero k] in
def rows (x : (t : Cell a) → Input a degree rate k I W t) (j : Fin m) :
    Output a degree rate P W j :=
  bounded T (fun t : Fin (a j) => degree ⟨j,t⟩) (fun t => rate ⟨j,t⟩)
    (fun t => hr ⟨j,t⟩) (fun t => x ⟨j,t⟩)

omit [CharZero k] in
theorem rows_edit [DecidableEq (Cell a)] (x : (t : Cell a) → Input a degree rate k I W t)
    (s : Cell a) (v : Input a degree rate k I W s) :
    rows a degree rate T hr (Function.update x s v) =
      Function.update (rows a degree rate T hr x) s.1
        (bounded T (fun t : Fin (a s.1) => degree ⟨s.1,t⟩) (fun t => rate ⟨s.1,t⟩)
          (fun t => hr ⟨s.1,t⟩) (Function.update (fun t => x ⟨s.1,t⟩) s.2 v)) := by
  rcases s with ⟨j,i⟩
  funext b
  by_cases e : b=j
  · subst b
    rw [Function.update_self]
    exact congrArg (bounded T (fun t : Fin (a j) => degree ⟨j,t⟩) (fun t => rate ⟨j,t⟩)
      (fun t => hr ⟨j,t⟩)) (same_edit x j i v)
  · rw [Function.update_of_ne e]
    exact congrArg (bounded T (fun t : Fin (a b) => degree ⟨b,t⟩) (fun t => rate ⟨b,t⟩)
      (fun t => hr ⟨b,t⟩)) (other_edit x j b i v e)

omit [CharZero k] in
def pack : MultilinearMap k (Input a degree rate k I W)
    (⨂[k] j, Output a degree rate P W j) where
  toFun x := PiTensorProduct.tprod k (rows a degree rate T hr x)
  map_update_add' := by
    intro e x s v w
    -- The edit lemmas bind the actual DecidableEq argument of this slot.
    simp only [rows_edit a degree rate T hr,MultilinearMap.map_update_add]
  map_update_smul' := by
    intro e x s t v
    simp only [rows_edit a degree rate T hr,MultilinearMap.map_update_smul]

omit [CharZero k] in
def expandBlocks : (⨂[k] t, Input a degree rate k I W t) →ₗ[k]
    (⨂[k] j, Output a degree rate P W j) :=
  PiTensorProduct.lift (pack a degree rate T hr)

omit [CharZero k] in
theorem expandBlocks_at (x : (t : Cell a) → Input a degree rate k I W t) :
    expandBlocks a degree rate T hr (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (rows a degree rate T hr x) :=
  PiTensorProduct.lift.tprod x

#print axioms rows_edit
#print axioms pack
#print axioms expandBlocks
#print axioms expandBlocks_at

end Bang
end Homogeneous
end Shift
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
