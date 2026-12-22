import D5ActualSectionsEndFaceComposition
import HigherReconstruction.D5GeoCompletedChartFlat

/-! Flatness of the actual cochain slot over the original base scalar.
We apply the checked sandwich proof to Γ(U,T), with the very same B
action used by the actual Čech restriction, not a new section model. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B]

theorem nativeActualEndOnOpen_flat_over_actualBase
    (a : B →+* chartRing (⊤ : X.Opens)) (U : X.Opens) (T : X.Modules)
    (ringFlat :
      letI : Module B (X.presheaf.obj (op U)) :=
        Module.compHom (X.presheaf.obj (op U)) (nativeActualOpenBaseScalar a U)
      Module.Flat B (X.presheaf.obj (op U)))
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T)) :
    letI : Module B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
    Module.Flat B (NativeActualEndOnOpen T U) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let q : B →+* R := nativeActualOpenBaseScalar a U
  letI : Algebra B R := q.toAlgebra
  letI : Module.Flat B R := ringFlat
  letI : Module B (chartSections U T) := Module.compHom (chartSections U T) q
  letI : IsScalarTower B R (chartSections U T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module.Finite R (chartSections U T) := fin
  letI : Module.Projective R (chartSections U T) := proj
  exact HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.end_flat B R (chartSections U T)

#print axioms nativeActualEndOnOpen_flat_over_actualBase
end HigherReconstruction.D5ActualAffine
end
