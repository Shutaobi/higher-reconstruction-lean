import HigherReconstruction.DiagonalSection31ActualOddSideCharacter31
import HigherReconstruction.OddRoofCoordinates

/-! The character of the actual odd unary on the embedded even
coordinates and every signed shift, with no increase of support. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof (place place_single finiteLinear base_linear)
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))
variable (P : Palette k I) (R : Palette k J)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CharZero k] in
theorem actualOddDoublePlaceZero31 {T : Type*} (z : Letters k T) :
    HigherReconstruction.Characteristic.Unfold.double (place 0 z) = place 0 z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add u v hu hv => rw [map_add,map_add,hu,hv]
  | single t r =>
    rw [place_single,double_single]
    rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CharZero k] in
theorem actualOddShiftDoublePlaceZero31 {T : Type*} (n : ℤ) (z : Letters k T) :
    shift n (HigherReconstruction.Characteristic.Unfold.double (place 0 z)) = place n z := by
  rw [actualOddDoublePlaceZero31,LaurentRoof.shift_place]

theorem actualOddShiftDownstairs31 (n : ℤ) (x : Letters k P.S) :
    up L P R (place n x) =
      ((lambda L)^n).val • place n (finiteLinear (downstairs L) P R x) := by
  let a := P.basic.repr.symm (place 0 x)
  have ha : P.basic.repr a = place 0 x := P.basic.repr.apply_symm_apply _

  have hx : place n x = P.odd.repr (side n a) := by
    rw [← P.odd_translate,ha]
    exact (actualOddShiftDoublePlaceZero31 n x).symm
  have hB : R.basic.repr (projected L a) = place 0 (finiteLinear (downstairs L) P R x) := by
    have e := LaurentRoof.base_linear (downstairs L) P R x
    change R.basic.repr ((downstairs L).e (P.basic.repr.symm (place 0 x))) =
      place 0 (finiteLinear (downstairs L) P R x) at e
    exact e
  apply R.odd.repr.symm.injective
  rw [hx,up_decode,P.odd.repr.symm_apply_apply,
    actualOddSideCharacter31,map_smul]
  have hR : place n (finiteLinear (downstairs L) P R x) = R.odd.repr (side n (projected L a)) := by
    rw [← R.odd_translate,hB]
    exact (actualOddShiftDoublePlaceZero31 n (finiteLinear (downstairs L) P R x)).symm
  rw [hR,R.odd.repr.symm_apply_apply]

#print axioms actualOddDoublePlaceZero31
#print axioms actualOddShiftDoublePlaceZero31
#print axioms actualOddShiftDownstairs31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
