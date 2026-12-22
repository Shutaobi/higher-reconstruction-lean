import HigherReconstruction.OddRoofCFThetaBlade
import HigherReconstruction.OddRoofCFThetaList
import HigherReconstruction.OddRoofCFProject
import HigherReconstruction.OddRoofCFSlotU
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

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle (Label)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent (Hit)
variable [CharZero k]

theorem theta_joint (o : Labels I) (k : Type) [Field k] [CharZero k]
    (i : I) (r : ℤ) (S : Finset I) :
    Edge.D k i (joint o k (r,S)) =
      if i∈S then χ k (belowCount o (some i) (S.map Function.Embedding.some) : ℤ) •
        joint o k (r,S.erase i) else 0 := by
  rw [joint_eq,joint_eq]
  change Graph.diff k i (period k r • Weight.CellLink.vector o k S) = _
  rw [map_smul]
  change period k r • Edge.D k i (Weight.CellLink.vector o k S) = _
  rw [theta_vector]
  split <;> first | rw [smul_zero] | rw [smul_comm]

theorem coord_theta (o : Labels I) (a : Option I → ℕ) (i : I) (v : Exterior k I) :
    coord o (some i) (slot o a v) = slot o a (Edge.D k i v) := by
  suffices (coord o (some i)).comp (slot (k:=k) o a) = (slot o a).comp (Edge.D k i) from
    LinearMap.congr_fun this v
  apply (joint o k).ext
  rintro ⟨r,S⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,theta_joint,slot_joint,
    coord,theta_attach,theta_coefficient]
  split
  · rw [map_smul,map_smul,slot_joint]
  rw [map_zero,map_zero]

def label : Option I → Label I
  | some i => .exterior i
  | none => .ordinary

theorem hit (o : Labels I) (P : Palette k I) (a : Option I → ℕ) (c : Option I)
    (v : Exterior k I) :
    coord o c (slot o a v) = slot o a (((label c).hit k).act P v) := by
  cases c with
  | some i => exact coord_theta o a i v
  | none =>
    rw [label, Label.hit, Hit.act, pow_one,coord_u o P]

#print axioms theta_joint
#print axioms coord_theta
#print axioms hit
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
