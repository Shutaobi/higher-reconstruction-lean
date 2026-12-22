import HigherReconstruction.OddRoofCFScalars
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

theorem sub (x y : LP k I) : poly f (x-y) = poly f x - poly f y := by
  funext s
  exact _root_.map_sub (la f) (x s) (y s)

variable [DecidableEq I]

theorem atom (j : Key I) :
    poly f (Cut.keyAtom j (1:k)) = Cut.keyAtom j (1:h) := by
  rw [atom_blade,atom_blade]
  funext S
  rw [poly,Weight.blade,Weight.blade]
  split
  · rw [at_mon,MvPowerSeries.map_monomial,map_one]
  exact map_zero _

theorem exterior (o : Labels I) (c : Option I) (x : LP k I) (S : Finset (Option I)) :
    la f (contract (Weight.order o) c x S) = contract (Weight.order o) c (poly f x) S := by
  rw [contract,contract]
  split
  · exact map_zero _
  rw [map_mul,map_pow,map_neg,map_one]
  rfl

variable [Fintype I]

theorem direction (o : Labels I) (x y : LP k I) :
    poly f (Weight.half o x y) = Weight.half o (poly f x) (poly f y) := by
  funext S
  rw [poly,Weight.half,Weight.half]
  simp only [HigherReconstruction.ContactFormal.Series.wedge,map_sum,map_mul,map_pow,
    map_neg,map_one,derivative,exterior]
  rfl

theorem schouten (o : Labels I) (p q : ℤ) (x y : LP k I) :
    poly f (Weight.br o p q x y) = Weight.br o p q (poly f x) (poly f y) := by
  rw [Weight.br_apply,Weight.br_apply,sub,map_smul,direction,direction]
  rw [show f (Weight.eps k p q) = Weight.eps h p q from map_sign f (p*q)]

theorem collision (o : Labels I) (i j : Key I) :
    poly f (pair o k i j) = pair o h i j := by
  change poly f (χ k (deg i-1) • Weight.br o (deg i) (deg j)
    (Cut.keyAtom i (1:k)) (Cut.keyAtom j (1:k))) =
    χ h (deg i-1) • Weight.br o (deg i) (deg j)
    (Cut.keyAtom i (1:h)) (Cut.keyAtom j (1:h))
  rw [map_smul,map_sign,schouten,atom,atom]

theorem coefficient (o : Labels I) (i j t : Key I) :
    Weight.entry t (pair o h i j) = f (Weight.entry t (pair o k i j)) := by
  rw [← collision f,read]
end Extend

theorem B_map [Fintype I] [DecidableEq I] (o : Labels I) (i j t : Key I) :
    B o h i j t = f (B o k i j t) := by
  rw [match_entry,match_entry,map_neg,Extend.coefficient f]

#print axioms Extend.sub
#print axioms Extend.atom
#print axioms Extend.exterior
#print axioms Extend.direction
#print axioms Extend.schouten
#print axioms Extend.collision
#print axioms Extend.coefficient
#print axioms B_map

end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
