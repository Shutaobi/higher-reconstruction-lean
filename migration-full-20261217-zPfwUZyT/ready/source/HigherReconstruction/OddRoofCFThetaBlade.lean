import HigherReconstruction.OddRoofCFRelease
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

theorem theta_attach (o : Labels I) (k : Type) [Field k] (a : Option I → ℕ)
    (b : ℤ × Finset I) (i : I) :
    contractL o (some i) (attach k o (a none) (coefficient k a b)) =
      attach k o (a none) (contractL o (some i) (coefficient k a b)) := by
  rw [attach]
  split
  · rfl
  rw [LinearMap.flip_apply,LinearMap.flip_apply,
    Weight.contract_rule o (colour_coefficient k a b),η,Weight.absent o (by simp),
    Weight.wedge_zero,smul_zero,add_zero]

theorem theta_coefficient (o : Labels I) (k : Type) [Field k] (a : Option I → ℕ)
    (r : ℤ) (S : Finset I) (i : I) :
    contractL o (some i) (coefficient k a (r,S)) =
      if i∈S then χ k (belowCount o (some i) (S.map Function.Embedding.some) : ℤ) •
        coefficient k a (r,S.erase i) else 0 := by
  rw [coefficient]
  dsimp only
  by_cases h : i∈S
  · have he : S.map Function.Embedding.some =
        insert (some i) ((S.erase i).map Function.Embedding.some) := by
      conv => lhs; rw [← insert_erase h,Finset.map_insert]
      rfl
    have hn : some i ∉ (S.erase i).map Function.Embedding.some := by simp
    rw [if_pos h,he,Weight.inserted o hn,Weight.below_insert o (some i) hn,
      if_neg (lt_irrefl _),zero_add,Weight.sign_act k,Weight.blade_scale]
    rfl
  rw [if_neg h,Weight.absent o (by simpa using h)]

#print axioms theta_attach
#print axioms theta_coefficient
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
