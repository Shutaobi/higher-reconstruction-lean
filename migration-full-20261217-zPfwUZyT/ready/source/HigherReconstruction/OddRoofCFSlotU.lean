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


open HigherReconstruction.ContactFormal.HKR.CF

omit [Fintype I] in
theorem carry_left (o : Labels I) (r : ℤ) (x y : LP k I) :
    carry r (wedgeL o x y) = wedgeL o (carry r x) y := by
  funext S
  rw [carry,Weight.wedge_apply,Weight.wedge_apply,Series.wedge,Series.wedge,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [carry]
  ac_rfl

omit [Fintype I] in
theorem du_attach (o : Labels I) (n : ℕ) (x : LP k I) :
    partialU k I (attach k o n x) = attach k o n (partialU k I x) := by
  have h : dL none (η k I) = 0 := by
    rw [η,Control.d_blade,applyCoordinate,LinearMap.neg_apply,← up_zero,up,uEuler_mon,
      Int.cast_zero,zero_mul,show mon 0 (0:MvPowerSeries I k) = 0 from Finsupp.single_zero _,
      neg_zero,Weight.blade_zero]
  rw [attach]
  split
  · rfl
  change du (wedgeL o x (η k I)) = wedgeL o (du x) (η k I)
  rw [du,eu,Weight.d_wedge,h,Weight.wedge_zero,add_zero,← LinearMap.neg_apply,
    ← map_neg (wedgeL o) (dL none x),carry_left]
  rfl

theorem du_coefficient (k : Type) [Field k] (a : Option I → ℕ) (b : ℤ × Finset I) :
    partialU k I (coefficient k a b) = (b.1:k) • coefficient k a (b.1-1,b.2) :=
  Control.du_mon _ _ _

variable [CharZero k]

theorem du_joint (o : Labels I) (P : Palette k I) (b : ℤ × Finset I) :
    Laurent.du P (joint o k b) = (b.1:k) • joint o k (b.1-1,b.2) := by
  rw [joint_eq,joint_eq]
  let w := b.2.sort (Weight.CellLink.rel o)
  have h := P.span ⟨w,rfl⟩
  refine Submodule.span_induction
    (p:=fun y _ => Laurent.du P (period k b.1 • y) =
      (b.1:k) • period k (b.1-1) • y) ?_ ?_ ?_ ?_ h
  · intro y hy
    exact Laurent.du_pure P b.1 ⟨y,hy⟩
  · simp
  · intro x y _ _ ex ey
    rw [smul_add,map_add,ex,ey,smul_add,smul_add]
  intro c x _ ex
  rw [smul_comm _ c,map_smul,ex,smul_comm (period k (b.1-1)) c,smul_comm (b.1:k) c]

theorem coord_u (o : Labels I) (P : Palette k I) (a : Option I → ℕ) (v : Exterior k I) :
    coord o none (slot o a v) = slot o a (Laurent.du P v) := by
  suffices (coord o none).comp (slot (k:=k) o a) = (slot o a).comp (Laurent.du P) from
    LinearMap.congr_fun this v
  apply (joint o k).ext
  intro b
  rw [LinearMap.comp_apply,LinearMap.comp_apply,du_joint,slot_joint,map_smul,slot_joint,
    coord,du_attach,du_coefficient,map_smul]

#print axioms carry_left
#print axioms du_attach
#print axioms du_coefficient
#print axioms du_joint
#print axioms coord_u
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
