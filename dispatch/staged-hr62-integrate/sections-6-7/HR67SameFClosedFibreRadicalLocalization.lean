import HigherReconstruction.HR67SameFClosedFibreAffineChartReduction
import HigherReconstruction.HR67SameFClosedFibreResidueOverlap
import Mathlib.RingTheory.Localization.Ideal

/-! The exact original radical ideals agree along a localization face.
The localization is for the algebra determined by the literal section
restriction, not an independently selected map between the same rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

local instance nativeSameFRadicalLocalizationChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFClosedFibreRadicalIdeal_face_eq_of_isLocalization
    (S : Submonoid (chartRing U))
    (localizes : @IsLocalization (chartRing U) _ S (chartRing W) _
      (X.presheaf.map (homOfLE h).op).hom.toAlgebra) :
    ((nativeSameFClosedFibreChartIdeal f U).radical).map
        (X.presheaf.map (homOfLE h).op).hom =
      (nativeSameFClosedFibreChartIdeal f W).radical := by
  let d : chartRing U →+* chartRing W := (X.presheaf.map (homOfLE h).op).hom
  letI : Algebra (chartRing U) (chartRing W) := d.toAlgebra
  letI : IsLocalization S (chartRing W) := localizes
  let I := nativeSameFClosedFibreChartIdeal f U
  have radicalMap : I.radical.map d = (I.map d).radical :=
    IsLocalization.map_radical S (chartRing W) I
  exact radicalMap.trans (congrArg (fun J : Ideal (chartRing W) => J.radical)
    (nativeSameFClosedFibreResidueIdeal_restrict f U W h))

#print axioms nativeSameFClosedFibreRadicalIdeal_face_eq_of_isLocalization
end HigherReconstruction.D5ActualAffine
end
