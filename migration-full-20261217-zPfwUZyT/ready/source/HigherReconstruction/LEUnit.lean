import HigherReconstruction.LESquare
import HigherReconstruction.HHCOSTauAlgebra

/-! Literal closed, split strict unit. In particular no condition
that the differential vanishes off the unit is imposed. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

namespace Coordinates
variable (P : Coordinates X)

open BarMarked BarNormalizedDefect BarDesuspension HHArityCone BarStageRestriction
open Characteristic.Unfold COS.Back
open scoped TensorProduct

theorem uncurved : P.differential 1 = 0 := by
  rw [differential,insertion_eq_marked,marked_one]

theorem raw_unit : Characteristic.Unfold.Unital P.w P.u P.raw where
  degree := by simp [w,P.degree_unit]
  closed := by rw [raw,P.un,X.val.d_one,map_zero,neg_zero]
  left a := by
    rw [raw,P.un,one_mul,w,P.degree_unit,zero_sub,sign_neg_one,neg_one_smul,P.b.repr_self]
  right a := by rw [raw,P.un,mul_one,P.b.repr_self]
  higher l _ h := by
    match l with
    | [] | [_] | [_,_] => simp at h
    | _::_::_::_ => rfl

theorem raw_split :
    ∃ p : Letters k P.I →ₗ[k] k, p (Finsupp.single P.u 1) = 1 ∧
      ∀ a, P.w a ≠ -1 → p (Finsupp.single a 1) = 0 := by
  refine ⟨Finsupp.lapply P.u,by simp,?_⟩
  intro a h
  have ne : P.u ≠ a := fun e => h (e ▸ P.raw_unit.degree)
  exact Finsupp.single_eq_of_ne ne

theorem signed_native :
    (∀ l, ∀ a ∈ (P.raw l).support, P.w a = degree P.w l + 1) ∧
    P.raw [] = 0 ∧ P.differential 1 = 0 ∧
    P.differential.comp P.differential = 0 ∧ Characteristic.Unfold.Unital P.w P.u P.raw :=
  ⟨P.raw_degree,P.raw_zero,P.uncurved,P.raw_square,P.raw_unit⟩

#print axioms uncurved
#print axioms raw_unit
#print axioms raw_split
#print axioms signed_native
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
