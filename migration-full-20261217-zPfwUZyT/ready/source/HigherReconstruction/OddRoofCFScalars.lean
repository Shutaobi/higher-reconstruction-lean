import HigherReconstruction.OddRoofCFMatch
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] 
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
variable {o : Weight.Labels I} {W : ℕ}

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


open HigherReconstruction.FormalSeriesPartial
variable {h : Type} [Field h] (f : k →+* h)
namespace Extend

def la : La k I →+* La h I :=
  AddMonoidAlgebra.mapRangeRingHom ℤ (MvPowerSeries.map f)

theorem at_power (x : La k I) (r : ℤ) :
    la f x r = MvPowerSeries.map f (x r) :=
  AddMonoidAlgebra.mapRangeRingHom_apply _ _ _

theorem at_mon (r : ℤ) (x : MvPowerSeries I k) :
    la f (mon r x) = mon r (MvPowerSeries.map f x) :=
  AddMonoidAlgebra.mapRangeRingHom_single _ _ _

def poly (x : LP k I) : LP h I := fun s => la f (x s)

theorem read (t : Key I) (x : LP k I) :
    Weight.entry t (poly f x) = f (Weight.entry t x) := by
  rw [Weight.entry_apply,poly,at_power,MvPowerSeries.coeff_map,Weight.entry_apply]

theorem map_sign (d : ℤ) : f (χ k d) = χ h d := by
  simp only [Weight.χ]; split <;> simp

theorem map_smul (c : k) (x : LP k I) : poly f (c • x) = f c • poly f x := by
  apply Weight.ext
  intro t
  rw [read,_root_.map_smul (Weight.entry t),_root_.map_smul (Weight.entry t),read,smul_eq_mul,map_mul,smul_eq_mul]

variable [DecidableEq I]

theorem partial_map (i : Option I) (r : ℤ) (x : MvPowerSeries I k) :
    MvPowerSeries.map f (Weight.DD i r x) = Weight.DD i r (MvPowerSeries.map f x) := by
  cases i with
  | none => rw [Weight.DD,Weight.DD,map_neg,map_mul,map_intCast]
  | some j =>
    apply MvPowerSeries.ext
    intro e
    rw [MvPowerSeries.coeff_map,Weight.DD,Weight.DD,coeff_partial,coeff_partial,
      MvPowerSeries.coeff_map,map_mul,map_natCast]

theorem derivative (i : Option I) (x : La k I) :
    la f (applyCoordinate i x) = applyCoordinate i (la f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y h₁ h₂ => rw [map_add,map_add,map_add,map_add,h₁,h₂]
  | single r x =>
    change la f (applyCoordinate i (mon r x)) = applyCoordinate i (la f (mon r x))
    rw [Weight.derivative_mon,at_mon,at_mon,Weight.derivative_mon,partial_map]

#print axioms at_power
#print axioms at_mon
#print axioms read
#print axioms map_sign
#print axioms map_smul
#print axioms partial_map
#print axioms derivative
end Extend
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
