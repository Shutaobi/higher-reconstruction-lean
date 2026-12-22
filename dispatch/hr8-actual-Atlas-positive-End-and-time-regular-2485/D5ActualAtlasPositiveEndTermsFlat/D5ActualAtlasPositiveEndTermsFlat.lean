import D5ActualAtlasNonemptyRingsFlat
import HigherReconstruction.D5GeoCompletedChartFlat

/-! The positive terms are flat over the original marked base, for
the actual End slots of the same local section module. The finite
projective assumption is exactly P's genuine chart data. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
variable {U : Fin m → X.Opens} {T : X.Modules}

theorem nativeActualAtlasPositiveEndTerms_flat
    (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))
    (initial : ∀ i : Fin m,
      letI : Algebra B (X.presheaf.obj (op (nativeAtlasFiniteIntersection U {i}))) :=
        (nativeActualOpenBaseScalar a (nativeAtlasFiniteIntersection U {i})).toAlgebra
      Module.Flat B (X.presheaf.obj (op (nativeAtlasFiniteIntersection U {i}))))
    (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    Module.Flat B (Positive m (NativeActualCechEndSlot U T) n) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  apply positive_flat B m (NativeActualCechEndSlot U T) (n:=n)
  intro s hs
  let W := nativeAtlasFiniteIntersection U s
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  let V := chartSections W T
  let q : B →+* A := nativeActualOpenBaseScalar a W
  letI : Algebra B A := q.toAlgebra
  letI : Module.Flat B A := nativeActualAtlasNonemptyRing_flat P a initial s hs
  letI : Module B V := Module.compHom V q
  letI : IsScalarTower B A V := by
    constructor
    intro b x y
    change (q b * x) • y = (q b) • (x • y)
    exact mul_smul (q b) x y
  letI : Module.Finite A V := P.fin s hs
  letI : Module.Projective A V := P.proj s hs
  let e : NativeActualCechEndSlot U T s ≃ₗ[B] Module.End A V :=
    { Equiv.refl _ with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => by
        apply LinearMap.ext
        intro x
        rfl }
  letI : Module.Flat B (Module.End A V) := end_flat B A V
  exact Module.Flat.of_linearEquiv e

#print axioms nativeActualAtlasPositiveEndTerms_flat
end HigherReconstruction.D5ActualAffine
end
