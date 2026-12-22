import HigherReconstruction.OddRoofCFDebit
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


variable [CharZero k]

/-- At a fixed exterior blade, project each Laurent coefficient to
symmetric-dual degree zero. No evaluation u=1 is used. -/
def component (o : Labels I) (S : Finset I) : La k I →ₗ[k] Exterior k I :=
  Finsupp.lsum k (fun r : ℤ =>
    (MvPowerSeries.coeff (0 : I →₀ ℕ)).smulRight (joint o k (r,S)))

/-- The actual projection: exclude the dual of u and retain just the
constant term in the commuting dual variables at every Laurent exponent. -/
def project (o : Labels I) : LP k I →ₗ[k] Exterior k I :=
  ∑ S : Finset I, (component (k:=k) o S).comp (LinearMap.proj (S.map Function.Embedding.some))

theorem component_mon (o : Labels I) (S : Finset I) (r : ℤ) (x : MvPowerSeries I k) :
    component o S (mon r x) = MvPowerSeries.coeff 0 x • joint o k (r,S) := by
  exact Finsupp.lsum_single k
    (fun t : ℤ => (MvPowerSeries.coeff (0 : I →₀ ℕ)).smulRight (joint o k (t,S))) r x

theorem project_blade (o : Labels I) (S : Finset I) (x : La k I) :
    project o (blade (S.map Function.Embedding.some) x) = component o S x := by
  rw [project,LinearMap.sum_apply,sum_eq_single_of_mem S (mem_univ _)]
  · rw [LinearMap.comp_apply,LinearMap.proj_apply,Weight.blade_at]
  intro T _ h
  have e : S.map Function.Embedding.some ≠ T.map Function.Embedding.some := by
    intro he
    exact h (Finset.map_injective Function.Embedding.some he.symm)
  rw [LinearMap.comp_apply,LinearMap.proj_apply,Weight.blade,if_neg e,map_zero]

theorem no_trailer (o : Labels I) (S : Finset (Option I)) (x : La k I) (hs : none ∈ S) :
    project o (blade S x) = 0 := by
  rw [project,LinearMap.sum_apply]
  apply sum_eq_zero
  intro T _
  have e : S ≠ T.map Function.Embedding.some := by
    intro he
    rw [he] at hs
    simp at hs
  rw [LinearMap.comp_apply,LinearMap.proj_apply,Weight.blade,if_neg e,map_zero]

theorem project_coefficient (o : Labels I) (a : Option I → ℕ) (b : ℤ × Finset I) :
    project o (coefficient k a b) = if power a = 0 then joint o k b else 0 := by
  rw [coefficient,project_blade,component_mon,MvPowerSeries.coeff_monomial]
  by_cases h : power a = 0
  · rw [if_pos h.symm,if_pos h,one_smul]
  rw [if_neg (Ne.symm h),if_neg h,zero_smul]

theorem project_appended (o : Labels I) (a : Option I → ℕ) (b : ℤ × Finset I) :
    project o (wedgeL o (coefficient k a b) (η k I)) = 0 := by
  rw [coefficient,η,Weight.blade_pair]
  split
  · exact no_trailer o _ _ (by simp)
  exact map_zero _

omit [CharZero k] [DecidableEq I] in
theorem idle (a : Option I → ℕ) (h : a none = 0) : power a = 0 ↔ a=0 := by
  constructor
  · intro e
    funext i
    cases i with
    | none => exact h
    | some i => rw [← power_at a i,e];rfl
  rintro rfl
  ext i
  rfl

theorem project_slot (o : Labels I) (a : Option I → ℕ) (v : Exterior k I) :
    project o (slot o a v) = if a = 0 then v else 0 := by
  suffices (project (k:=k) o).comp (slot o a) =
      (if a=0 then LinearMap.id else 0) by
    rw [← LinearMap.comp_apply,this]
    split <;> rfl
  apply (joint o k).ext
  intro b
  rw [LinearMap.comp_apply,slot_joint,attach]
  by_cases h : a none = 0
  · rw [if_pos h,LinearMap.id_apply,project_coefficient]
    by_cases e : a = 0
    · rw [if_pos ((idle a h).mpr e),if_pos e,LinearMap.id_apply]
    rw [if_neg (mt (idle a h).mp e),if_neg e,LinearMap.zero_apply]
  have hn : a ≠ 0 := fun e => h (congrFun e none)
  rw [if_neg h,LinearMap.flip_apply,project_appended,if_neg hn,LinearMap.zero_apply]

#print axioms component_mon
#print axioms project_blade
#print axioms no_trailer
#print axioms project_coefficient
#print axioms project_appended
#print axioms idle
#print axioms project_slot
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
