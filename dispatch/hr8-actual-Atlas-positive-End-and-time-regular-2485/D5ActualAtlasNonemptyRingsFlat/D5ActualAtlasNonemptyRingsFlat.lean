import D5ActualCechEndSectionFaces
import D5ActualLocalizationFlatBasic

/-! Every nonempty original affine face is flat over the same base
as soon as the actual original charts are. Use the exact principal
localization in the atlas data, not an abstract re-identification of
the two rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
variable {U : Fin m → X.Opens} {T : X.Modules}

theorem nativeActualAtlasNonemptyRing_flat
    (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))
    (initial : ∀ i : Fin m,
      letI : Algebra B (X.presheaf.obj (op (nativeAtlasFiniteIntersection U {i}))) :=
        (nativeActualOpenBaseScalar a (nativeAtlasFiniteIntersection U {i})).toAlgebra
      Module.Flat B (X.presheaf.obj (op (nativeAtlasFiniteIntersection U {i}))))
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    letI : Algebra B (X.presheaf.obj (op (nativeAtlasFiniteIntersection U s))) :=
      (nativeActualOpenBaseScalar a (nativeAtlasFiniteIntersection U s)).toAlgebra
    Module.Flat B (X.presheaf.obj (op (nativeAtlasFiniteIntersection U s))) := by
  obtain ⟨i, hi⟩ := hs
  let b : Finset (Fin m) := {i}
  have hb : b.Nonempty := ⟨i, Finset.mem_singleton_self i⟩
  have inc : b ⊆ s := Finset.singleton_subset_iff.mpr hi
  let V := nativeAtlasFiniteIntersection U b
  let W := nativeAtlasFiniteIntersection U s
  let h : W ≤ V := nativeAtlasFiniteIntersection_subset U inc
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  let E : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra B A := (nativeActualOpenBaseScalar a V).toAlgebra
  letI : Algebra B E := (nativeActualOpenBaseScalar a W).toAlgebra
  letI : Algebra A E := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  let S : Submonoid A := P.denominators hb inc
  letI : IsLocalization S E := P.ringLoc hb inc
  letI : Module.Flat B A := initial i
  letI : Module.Flat A E := actualLocalizationRing_flat A E S
  letI : IsScalarTower B A E := IsScalarTower.of_algebraMap_eq
    (fun b₀ => (nativeActualOpenBaseScalar_face a V W h b₀).symm)
  exact actualFlat_through_algebra B A E

#print axioms nativeActualAtlasNonemptyRing_flat
end HigherReconstruction.D5ActualAffine
end
