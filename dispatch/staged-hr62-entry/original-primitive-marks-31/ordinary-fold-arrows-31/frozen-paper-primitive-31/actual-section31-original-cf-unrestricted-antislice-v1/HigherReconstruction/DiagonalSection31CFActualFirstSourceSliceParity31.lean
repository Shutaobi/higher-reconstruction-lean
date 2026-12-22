import HigherReconstruction.DiagonalSection31CFActualFixedFirstGridSlice31

/-! No nonzero formal Laurent polyvector can have odd character in
one actual source slice: the same coefficient key records the period. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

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
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge (Geometry)
open scoped BigOperators


omit [Fintype I] [DecidableEq I] in
theorem firstKey_int_sub_ext31 (j : Key I) :
    Geometry.intChange j - Geometry.extChange j = 2 * j.r := by
  unfold Geometry.intChange Geometry.extChange Geometry.order
    Weight.deg Weight.arity Weight.exteriorChange Weight.theta
  ring

omit [Fintype I] [DecidableEq I] in
theorem firstKeySlice_eq_zero_of_odd_diff31 {n a e : ℤ} {x : LP k I}
    (hx : FirstKeySlice31 n a e x) (ho : ¬ Even (a-e)) : x = 0 := by
  apply Weight.ext
  intro j
  rw [map_zero]
  by_contra hn
  obtain ⟨_,ha,he⟩ := hx j hn
  apply ho
  rw [← ha,← he,firstKey_int_sub_ext31 j]
  exact ⟨j.r,by omega⟩

#print axioms firstKey_int_sub_ext31
#print axioms firstKeySlice_eq_zero_of_odd_diff31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
