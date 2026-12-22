import HigherReconstruction.OddRoofCFSlot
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
set_option maxHeartbeats 800000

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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} 

namespace Relabel
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
open HigherReconstruction.FormalSeriesPartial
open Weight.CellLink (joint joint_eq joint_total joint_total_support)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle (aerialInput)
set_option synthInstance.maxHeartbeats 180000

variable {a : Option I → ℕ} {d : ℤ} {v : Exterior k I}


theorem power_spend_none (a : Option I → ℕ) : power (spend a none) = power a := by
  ext i
  rw [power_at,power_at,spend,if_neg (by simp)]

theorem no_eta (o : Labels I) (k : Type) [Field k] (a : Option I → ℕ) (b : ℤ × Finset I) :
    contractL o none (coefficient k a b) = 0 := by
  rw [coefficient,Weight.absent o (by simp)]

theorem colour_coefficient (k : Type) [Field k] (a : Option I → ℕ) (b : ℤ × Finset I) :
    Colour (2*b.1+b.2.card) (coefficient k a b) := by
  intro s hs
  have e : b.2.map Function.Embedding.some = s := by
    by_contra e
    exact hs (if_neg e)
  rw [← e,card_map]
  omega

theorem wedge_unit (o : Labels I) (k : Type) [Field k] (a : Option I → ℕ) (b : ℤ × Finset I) :
    wedgeL o (coefficient k a b) (blade ∅ 1) = coefficient k a b := by
  rw [coefficient,Weight.blade_pair,if_pos (by simp),union_empty]
  simp [HigherReconstruction.ContactFormal.Series.cross]

omit [Fintype I] in
theorem spent_none (a : Option I → ℕ) (h : a none ≤ 1) :
    spend a none none = 0 := by
  rw [spend,if_pos rfl]
  omega

theorem no_change (k : Type) [Field k] (a : Option I → ℕ) (b : ℤ × Finset I) :
    coefficient k (spend a none) b = coefficient k a b := by
  rw [coefficient,coefficient,power_spend_none]

variable [CharZero k]

theorem dual_u_joint (o : Labels I) (a : Option I → ℕ) (h : a none ≤ 1)
    (b : ℤ × Finset I) :
    dual (k:=k) o none (slot o a (joint o k b)) =
      (a none:k) • (χ k (2*b.1+b.2.card) • slot o (spend a none) (joint o k b)) := by
  rw [slot_joint,slot_joint,spent_none a h,no_change,attach,attach,if_pos rfl,dual]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h
  · rw [h,if_pos rfl,LinearMap.id_apply,no_eta,Nat.cast_zero,zero_smul]
  rw [h,if_neg (by decide),LinearMap.flip_apply,LinearMap.id_apply,Nat.cast_one,one_smul,
    Weight.contract_rule o (colour_coefficient k a b),no_eta,Weight.zero_wedge,zero_add,
    η,Control.contract_one,wedge_unit]

theorem dual_u (o : Labels I) (a : Option I → ℕ) (h : a none ≤ 1)
    (hx : v ∈ piece k I d) :
    dual o none (slot o a v) =
      (a none:k) • (χ k d • slot o (spend a none) v) := by
  rw [← (joint o k).linearCombination_repr v,Finsupp.linearCombination_apply,Finsupp.sum]
  simp only [map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro b hb
  have e := joint_total_support o hx (Finsupp.mem_support_iff.mp hb)
  rw [map_smul,map_smul,dual_u_joint o a h,map_smul,e,
    smul_comm _ (a none:k),smul_comm _ (χ k d)]

#print axioms power_spend_none
#print axioms no_eta
#print axioms colour_coefficient
#print axioms wedge_unit
#print axioms spent_none
#print axioms no_change
#print axioms dual_u_joint
#print axioms dual_u
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
