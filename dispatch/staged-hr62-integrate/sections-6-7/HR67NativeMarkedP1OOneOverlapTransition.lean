import HROriginalKMMarkedP1Native
import D5ActualSectionsEndFaceComposition

/-! The positive degree-one coordinate change on the actual common
scheme of the two marked projective-line charts. With t = T₁/T₀,
right-chart coefficients go to left-chart coefficients by multiplication
by t. We realize t and its reciprocal on every actual open of this
same intersection, naturally for the genuine structure restrictions.
This is overlap data, not yet a construction of a globally glued line
or an identification with the original geometry's chosen L₁. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

local instance nativeSameFMarkedP1CommonChartCommRing (W : (lineCommon R).Opens) :
    CommRing (chartRing W) :=
  inferInstanceAs (CommRing ((lineCommon R).presheaf.obj (op W)))

private def nativeSameFMarkedP1CommonOpenScalar (W : (lineCommon R).Opens) :
    LineCommonRing R →+* chartRing W :=
  nativeActualOpenBaseScalar (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing R))).inv.hom W

def nativeSameFMarkedP1OOneOverlapTransition (W : (lineCommon R).Opens) :
    (chartRing W)ˣ where
  val := nativeSameFMarkedP1CommonOpenScalar R W (lineCommonRead R (lineX R))
  inv := nativeSameFMarkedP1CommonOpenScalar R W (lineCommonInv R)
  val_inv := by
    rw [← map_mul, lineCommon_mul_inv, map_one]
  inv_val := by
    rw [← map_mul, mul_comm (lineCommonInv R) (lineCommonRead R (lineX R)),
      lineCommon_mul_inv, map_one]

theorem nativeSameFMarkedP1OOneOverlapTransition_face (U W : (lineCommon R).Opens) (h : W ≤ U) :
    Units.map (((lineCommon R).presheaf.map (homOfLE h).op).hom.toMonoidHom)
        (nativeSameFMarkedP1OOneOverlapTransition R U) =
      nativeSameFMarkedP1OOneOverlapTransition R W := by
  apply Units.ext
  exact nativeActualOpenBaseScalar_face (Scheme.ΓSpecIso (CommRingCat.of (LineCommonRing R))).inv.hom
    U W h (lineCommonRead R (lineX R))

#print axioms nativeSameFMarkedP1OOneOverlapTransition
#print axioms nativeSameFMarkedP1OOneOverlapTransition_face
end HigherReconstruction.D5ActualAffine
end
