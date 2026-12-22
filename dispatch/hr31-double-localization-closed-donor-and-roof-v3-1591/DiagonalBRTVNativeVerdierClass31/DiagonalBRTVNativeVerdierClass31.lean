import HigherReconstruction.DiagonalBRTVNativeLeftRoof31

/-! The exact remaining bridge to a genuine Verdier cone criterion.
Once the native mapping-cone triangles are identified in the actual
derived category, verification on these native maps determines the entire
Verdier denominator property. The result does not require an assumed
equation in any target H⁰ category. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

/-- Every first-derived arrow is isomorphic as an arrow to the image of a
literal chain map, rather than merely composing inverses formally. -/
theorem derived_arrow_iso_native31 {X Y : FirstDerived R} (f : X ⟶ Y) :
    ∃ (A B : BoundedCoh R) (g : A ⟶ B),
      Nonempty (Arrow.mk ((qAc R).map g) ≅ Arrow.mk f) := by
  obtain ⟨A,rfl⟩ := (NativeLeftRoof31.objects R).surjective X
  obtain ⟨B,rfl⟩ := (NativeLeftRoof31.objects R).surjective Y
  obtain ⟨C,g,s,hs,h⟩ := NativeLeftRoof31.every_arrow_has_native_left_roof f
  letI : IsIso ((qAc R).map s) := qAc_inverts s hs
  have e : Arrow.mk f ≅ Arrow.mk ((qAc R).map g) :=
    Arrow.isoMk' f ((qAc R).map g) (Iso.refl _) (asIso ((qAc R).map s))
      (by simpa only [Iso.refl_hom, Category.id_comp] using h.symm)
  exact ⟨A,C,g,⟨e.symm⟩⟩

/-- Local cone compatibility suffices; no global saturation assumption.
The criterion is only an equality of object perfectness for images of
literal native cones. -/
theorem perfectConeDerived31_eq_of_native_criterion
    (W : MorphismProperty (FirstDerived R)) [W.RespectsIso]
    (nativeConeCriterion : ∀ {A B : BoundedCoh R} (f : A ⟶ B),
      W ((qAc R).map f) ↔ nativePerfectK31 R (chainCone31 f)) :
    perfectConeDerived31 R = W := by
  apply MorphismProperty.ext
  intro X Y f
  constructor
  · rintro ⟨A,B,g,hg,⟨e⟩⟩
    exact (W.arrow_mk_iso_iff e).1 ((nativeConeCriterion g).2 hg)
  · intro hf
    obtain ⟨A,B,g,⟨e⟩⟩ := derived_arrow_iso_native31 f
    exact ⟨A,B,g,(nativeConeCriterion g).1 ((W.arrow_mk_iso_iff e).2 hf),⟨e⟩⟩

#print axioms derived_arrow_iso_native31
#print axioms perfectConeDerived31_eq_of_native_criterion
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
