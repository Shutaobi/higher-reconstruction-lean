import HigherReconstruction.OddRoofCFEta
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

variable {i j t : Key I} {X Y : LP k I} {A B : ℤ}


def carry (a : ℤ) (x : LP k I) : LP k I :=
  fun s => up k I a * x s

def eu (x : LP k I) : LP k I := -dL none x

def du (x : LP k I) : LP k I := carry (-1) (eu x)

omit [Fintype I] in
theorem eu_at (x : LP k I) (s : Finset (Option I)) :
    eu x s = uEuler (x s) := by
  rw [eu,Pi.neg_apply,Weight.d_apply,applyCoordinate,LinearMap.neg_apply,neg_neg]

omit [Fintype I] [DecidableEq I] in
theorem eu_prod (x y : La k I) :
    uEuler (x*y) = uEuler x * y + x * uEuler y := by
  classical
  apply neg_injective
  have e := Weight.coefficient_rule none x y
  rw [applyCoordinate,LinearMap.neg_apply,LinearMap.neg_apply,LinearMap.neg_apply] at e
  rw [e,neg_add]
  exact congrArg₂ (· + ·) (neg_mul (uEuler x) y) (mul_neg x (uEuler y))

omit [Fintype I] in
theorem eu_rebase (x : LP k I) :
    eu (rebase k I x) = rebase k I (eu x + pickη x) := by
  funext s
  rw [eu_at,rebase_at,rebase_at,Pi.add_apply,eu_at,eu_prod,pickη,Weight.eta]
  by_cases h : none ∈ s
  · rw [if_pos h,if_pos h,up,uEuler_mon,Int.cast_one,one_mul,mul_add,add_comm]
  rw [if_neg h,if_neg h,up,uEuler_mon,Int.cast_zero,zero_mul]
  rw [show mon 0 (0:MvPowerSeries I k) = 0 from Finsupp.single_zero _,zero_mul,
    zero_add,add_zero]

omit [Fintype I] in
theorem dx_rebase (i : I) (x : LP k I) :
    dL (some i) (rebase k I x) = rebase k I (dL (some i) x) := by
  funext s
  rw [Weight.d_apply,rebase_at,rebase_at,Weight.d_apply,
    Weight.coefficient_rule,applyCoordinate,up,dx_mon]
  simp [mon]

omit [Fintype I] in
theorem contraction_x (o : Labels I) (i : I) (x : LP k I) :
    contractL o (some i) (rebase k I x) = rebase k I (contractL o (some i) x) := by
  funext s
  rw [Weight.contracted,rebase_at,rebase_at,Weight.contracted]
  by_cases h : some i ∈ s
  · rw [if_pos h,if_pos h,mul_zero]
  rw [if_neg h,if_neg h,show eta (insert (some i) s) = eta s by simp [Weight.eta]]
  ac_rfl

omit [Fintype I] in
theorem contraction_u (o : Labels I) (x : LP k I) :
    contractL o none (rebase k I x) = carry 1 (rebase k I (contractL o none x)) := by
  funext s
  rw [Weight.contracted,carry,rebase_at,rebase_at,Weight.contracted]
  by_cases h : none ∈ s
  · rw [if_pos h,if_pos h,mul_zero,mul_zero]
  rw [if_neg h,if_neg h,show eta (insert none s) = 1 by simp [Weight.eta],
    show eta s = 0 from if_neg h,up_zero,one_mul]
  ac_rfl

omit [Fintype I] in
theorem carry_cancel (o : Labels I) (x y : LP k I) :
    wedgeL o (carry 1 x) (carry (-1) y) = wedgeL o x y := by
  funext s
  rw [Weight.wedge_apply,Weight.wedge_apply,Series.wedge,Series.wedge]
  apply sum_congr rfl
  intro a _
  rw [carry,carry]
  generalize (-1:La k I)^_ = u
  calc
    _ = (up k I 1 * up k I (-1)) * (u * x a * y (s \ a)) := by ac_rfl
    _ = _ := by rw [← up_add,add_neg_cancel,up_zero,one_mul]

#print axioms eu_at
#print axioms eu_prod
#print axioms eu_rebase
#print axioms dx_rebase
#print axioms contraction_x
#print axioms contraction_u
#print axioms carry_cancel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
