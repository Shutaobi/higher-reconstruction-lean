import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps

/-! The ordinary monic axis cut, usable only after the original
wall chart rings and evaluation coordinates have been identified. -/
noncomputable section
open Polynomial
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {R : Type u} [CommRing R] (a : R)

theorem actualWallAxisEval_ker :
    RingHom.ker (evalRingHom a) = Ideal.span ({X - C a} : Set (Polynomial R)) := by
  ext p
  calc
    _ ↔ IsRoot p a := Iff.rfl
    _ ↔ X - C a ∣ p := dvd_iff_isRoot.symm
    _ ↔ _ := Ideal.mem_span_singleton.symm

theorem actualWallAxisEval_surjective : Function.Surjective (evalRingHom a) :=
  fun z => ⟨C z, eval_C⟩

theorem actualWallAxisEval_regular : IsRegular (X-C a) :=
  (monic_X_sub_C a).isRegular

#print axioms actualWallAxisEval_ker
#print axioms actualWallAxisEval_surjective
#print axioms actualWallAxisEval_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
