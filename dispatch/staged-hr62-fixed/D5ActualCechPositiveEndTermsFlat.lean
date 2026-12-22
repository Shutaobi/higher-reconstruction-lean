import D5ActualEndOnOpenBaseFlat
import D5ActualCechEndSectionFaces

/-! Flatness of the nonempty positive Čech terms over the original
base, once the actual open-ring maps are flat. This concerns the actual
cochains of the original T and not positive-degree exactness. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
variable {U : Fin m → X.Opens} {T : X.Modules}

theorem positive_actual_EndTerms_flat
    (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))
    (baseFlat : ∀ (s : Finset (Fin m)), s.Nonempty →
      let W := nativeAtlasFiniteIntersection U s
      letI : Module B (X.presheaf.obj (op W)) :=
        Module.compHom (X.presheaf.obj (op W)) (nativeActualOpenBaseScalar a W)
      Module.Flat B (X.presheaf.obj (op W))) (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    Module.Flat B (Positive m (NativeActualCechEndSlot U T) n) := by
  let E := NativeActualCechEndSlot U T
  letI (s : Finset (Fin m)) : Module B (E s) :=
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  change Module.Flat B (Positive m E n)
  exact positive_flat B m E (fun s hs => nativeActualEndOnOpen_flat_over_actualBase a
    (nativeAtlasFiniteIntersection U s) T (baseFlat s hs) (P.fin s hs) (P.proj s hs)) n

#print axioms positive_actual_EndTerms_flat
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
