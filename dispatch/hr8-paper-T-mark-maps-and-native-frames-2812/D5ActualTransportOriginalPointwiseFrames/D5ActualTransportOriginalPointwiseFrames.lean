import D5ActualTransportIsoFreeRetract
import D5ActualAtlasFiniteIntersectionTFiniteProjective
import D5ActualOriginalFirstOrderedAtlas

/-! A local frame of the given original U is a local frame of the
same transported sheaf on the actual native old six-chart scheme.
Its locality is read at the image of the selected point, not supplied
again as an independent assumption about a bundle named T₀. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualTransportPointwiseFrames (ε : X ≅ Y) {T : Y.Modules} {U : Y.Opens}
    (point : NativeActualTPointwiseSplit T U) :
    NativeActualTPointwiseSplit ((nativeActualBundleTransportAlongIso ε).obj T) (ε.hom ⁻¹ᵁ U) := by
  intro x hx
  obtain ⟨W, hWU, hxW, n, ⟨F⟩⟩ := point (ε.hom.base x) hx
  exact ⟨ε.hom ⁻¹ᵁ W, fun _ ha => hWU ha, hxW, n, ⟨nativeActualTransportIsoFreeRetract ε F⟩⟩

theorem nativeActualTransportPointwiseFrames_top (ε : X ≅ Y) {T : Y.Modules}
    (point : NativeActualTPointwiseSplit T (⊤ : Y.Opens)) :
    NativeActualTPointwiseSplit ((nativeActualBundleTransportAlongIso ε).obj T) (⊤ : X.Opens) := by
  simpa only [nativeActualIso_preimage_top] using (nativeActualTransportPointwiseFrames ε point)

theorem nativeD5OriginalTransportedBundle_pointwiseSix
    (K : Type u) [Field K] [CharZero K] (ε : literalSixChartScheme K ≅ Y) {T : Y.Modules}
    (point : NativeActualTPointwiseSplit T (⊤ : Y.Opens)) (a : Fin 6) :
    NativeActualTPointwiseSplit ((nativeActualBundleTransportAlongIso ε).obj T)
      (nativeD5OriginalSixOrderedAtlas K a) :=
  (nativeActualTransportPointwiseFrames_top ε point).onSubopen le_top

#print axioms nativeActualTransportPointwiseFrames
#print axioms nativeActualTransportPointwiseFrames_top
#print axioms nativeD5OriginalTransportedBundle_pointwiseSix
end HigherReconstruction.D5ActualAffine
end
