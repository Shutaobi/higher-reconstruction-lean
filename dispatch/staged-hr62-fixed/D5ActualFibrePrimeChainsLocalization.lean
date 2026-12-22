import D5ActualFibrePrimeChains
import Mathlib.RingTheory.Localization.Basic

/-! Comap strictly retains ideal inclusions for a surjective image
of a localization. This uses the existing denominator of every
element and does not assume the named principal open is nonempty. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u v w
variable {R : Type u} {L : Type v} {A : Type w}
variable [CommRing R] [CommRing L] [CommRing A] [Algebra R L]
variable {S : Submonoid R} [IsLocalization S L]

theorem unitScaled_of_localization_and_surjective (f : L →+* A)
    (hf : Function.Surjective f) :
    UnitScaledSurjective (f.comp (algebraMap R L)) := by
  intro a
  obtain ⟨b, rfl⟩ := hf a
  obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.surj S b
  refine ⟨num, (den : R), (IsLocalization.map_units L den).map f, ?_⟩
  change f b * f (algebraMap R L (den : R)) = f (algebraMap R L num)
  exact (map_mul f b _).symm.trans (congrArg f h)

#print axioms unitScaled_of_localization_and_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Height
