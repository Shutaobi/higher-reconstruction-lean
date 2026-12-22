import HigherReconstruction.HHBarUnfoldCliff
import Mathlib.Algebra.MonoidAlgebra.Basic
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Full scalar action of the Laurent polynomial ring, including *negative*
powers. The slot identity is an equality of linear maps, not a count or an
equation restricted to a unit scalar. -/

def factor (d : Bool) : ℤ := if d then 2 else 1

def act (k B : Type*) [Field k] (d : Bool) :
    Multiplicative ℤ →* Module.End k (Letters k (B × ℤ)) where
  toFun n := shift (factor d*n.toAdd)
  map_one' := by
    apply LinearMap.ext
    intro x
    change shift (factor d*0) x = x
    rw [mul_zero, shift_zero]
  map_mul' i j := by
    apply LinearMap.ext
    intro x
    change shift (factor d*(i.toAdd+j.toAdd)) x =
      shift (factor d*i.toAdd) (shift (factor d*j.toAdd) x)
    rw [shift_join, mul_add, add_comm]

def periodAction (k B : Type*) [Field k] (d : Bool) :
    AddMonoidAlgebra k ℤ →ₐ[k] Module.End k (Letters k (B × ℤ)) :=
  AddMonoidAlgebra.lift _ _ _ (act k B d)

theorem period_single (d : Bool) (i : ℤ) (c : k) (x : Letters k (B × ℤ)) :
    periodAction k B d (AddMonoidAlgebra.single i c) x = c • shift (factor d*i) x := by
  rw [periodAction, AddMonoidAlgebra.lift_single]
  rfl

def slotMap (f : List A → Letters k B) (l r : List A) : Letters k A →ₗ[k] Letters k B :=
  Finsupp.linearCombination k (fun b => f (l ++ b::r))

variable {δ : ℤ} {f : List A → Letters k B}

/-- Extension in one slot, with all other slots fixed at arbitrary monomial
arguments. The slot is arbitrary and the words on either side are unbounded. -/
theorem Parity.balanced (hf : Parity g h δ f) (d : Bool) (l r : List (A × ℤ))
    (u : AddMonoidAlgebra k ℤ) :
    (slotMap (lift d g h δ f) l r).comp (periodAction k A d u) =
      (periodAction k B d u).comp (slotMap (lift d g h δ f) l r) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add v w hv hw =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hv, hw]
  | single j c =>
    apply Finsupp.lhom_ext
    rintro ⟨a,i⟩ s
    have e : lift d g h δ f (l ++ (a,i+factor d*j)::r) =
        shift (factor d*j) (lift d g h δ f (l ++ (a,i)::r)) := by
      cases d with
      | false => simpa [factor] using even_slot g h δ f l r a i j
      | true => exact hf.odd_slot l r a i j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, period_single, period_single,
      map_smul, shift_single, slotMap, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, e, map_smul]

#print axioms Parity.balanced
end HigherReconstruction.Characteristic.Unfold
