import HigherReconstruction.OddRoofGraphTransfer
/-! The finite-coordinate map in the full transfer is exactly the
exterior extension of the normalized GL, on the actual palettes. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

variable (P : Palette k I) (R : Palette k J)

theorem at_zero (x : Letters k P.S) :
    P.basic.repr.symm (place 0 x) = P.flat x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | single a r => rw [place_single,unrepr,P.basic_axis,P.flat_single]

theorem flat_injective : Function.Injective P.flat := by
  intro x y h
  rw [← at_zero,← at_zero] at h
  have q := congrArg forget (P.basic.repr.symm.injective h)
  rwa [forget_place,forget_place] at q

theorem finite_representatives (x : Letters k P.S) :
    R.flat (finiteLinear L P R x) = L.e (P.flat x) := by
  rw [← at_zero,← at_zero]
  change R.basic.repr.symm (place 0 (matrix L P R x)) = _
  rw [← base_linear]
  exact R.basic.repr.symm_apply_apply _

theorem finite_unit :
    finiteLinear L P R (Finsupp.single P.u 1) = Finsupp.single R.u 1 := by
  apply flat_injective R
  rw [finite_representatives,P.flat_single,R.flat_single,one_smul,one_smul]
  exact map_one L.toTotal.ring

theorem gl_theta (i : I) :
    L.e (theta k i) = sectionOne (evenGL L (Pi.single i 1)) := by
  have h := (even_formula L).1 (Pi.single i 1)
  rwa [section_single,one_smul] at h

theorem gl_axis (i : I) :
    finiteLinear L P R (P.axis i) = ∑ j : J, (evenGL L (Pi.single i 1)) j • R.axis j := by
  apply flat_injective R
  rw [finite_representatives,P.flat_axis,gl_theta,sectionOne,map_sum]
  simp only [map_smul,R.flat_axis]

theorem gl_inverse : evenGL L.symm = (evenGL L).symm := by
  apply LinearEquiv.ext
  intro v
  have e : sectionOne (evenGL L.symm v) = sectionOne ((evenGL L).symm v) :=
    ((even_formula L.symm).1 v).symm.trans ((even_formula L).2.1 v)
  simpa only [section_value] using congrArg (Characteristic.K.HExt.first k I) e

theorem gl_axis_inverse (j : J) :
    (finiteLinear L P R).symm (R.axis j) =
      ∑ i : I, ((evenGL L).symm (Pi.single j 1)) i • P.axis i := by
  rw [← gl_inverse]
  exact gl_axis L.symm R P j

theorem gl_wedge (w : List I) :
    L.e (wedge k w) = (w.map (fun i => sectionOne (evenGL L (Pi.single i 1)))).prod := by
  induction w with
  | nil => exact map_one L.toTotal.ring
  | cons i w ih => rw [wedge_cons,L.mul,gl_theta,ih,List.map_cons,List.prod_cons]

theorem gl_basis (a : P.S) :
    R.flat (finiteLinear L P R (Finsupp.single a 1)) =
      ((P.repr a).map (fun i => sectionOne (evenGL L (Pi.single i 1)))).prod := by
  rw [finite_representatives,P.flat_single,one_smul,← P.word_eq a,gl_wedge]

#print axioms finite_representatives
#print axioms finite_unit
#print axioms gl_axis
#print axioms gl_axis_inverse
#print axioms gl_basis
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
