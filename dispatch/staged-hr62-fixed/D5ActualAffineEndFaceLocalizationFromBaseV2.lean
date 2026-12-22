import D5ActualAffineEndTopRestrictionLinear
import D5ActualLocalizedModuleRestrictBase
import D5ActualCechZeroOverlapGlue

/-! A chart End restriction localizes over the original base when its
actual ring and T section maps localize at the image of that same
submonoid. Finite projectivity is used only on this genuine chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules} {W V : X.Opens}
variable {B : Type u} [CommRing B]

theorem nativeActualAffineEndFace_localizes_over_base
    (a : B →+* chartRing (⊤ : X.Opens)) (h : V ≤ W)
    (D : NativeOriginalAtlasOverlapData T W W) (S : Submonoid B)
    (ringLoc :
      let C : CommRingCat.{u} := X.presheaf.obj (op W)
      letI : Algebra B C := (show B →+* C from nativeActualOpenBaseScalar a W).toAlgebra
      NativeActualRingLocalizes W V h (Algebra.algebraMapSubmonoid C S))
    (modLoc :
      let C : CommRingCat.{u} := X.presheaf.obj (op W)
      letI : Algebra B C := (show B →+* C from nativeActualOpenBaseScalar a W).toAlgebra
      NativeActualModuleLocalizes W V h T (Algebra.algebraMapSubmonoid C S))
    (fin : Module.Finite (chartRing W) (chartSections W T))
    (proj : Module.Projective (chartRing W) (chartSections W T)) :
    letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    letI : Module B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
    IsLocalizedModule S (D.chartEndRestrictLinear a h) := by
  let C : CommRingCat.{u} := X.presheaf.obj (op W)
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Algebra B C := (show B →+* C from nativeActualOpenBaseScalar a W).toAlgebra
  letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
  letI : Module B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
  letI : Module C (NativeActualEndOnOpen T V) := nativeActualEndOnOpenModule W V h T
  letI : IsScalarTower B C (NativeActualEndOnOpen T W) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B C (NativeActualEndOnOpen T V) :=
    IsScalarTower.of_algebraMap_smul (fun b f => by
      let g : Module.End A (chartSections V T) := f
      let c : A := (X.presheaf.map (homOfLE h).op).hom (nativeActualOpenBaseScalar a W b)
      let d : A := nativeActualOpenBaseScalar a V b
      change c • g = d • g
      exact congrArg (fun z : A => z • g) (nativeActualOpenBaseScalar_face a W V h b))
  let S' := Algebra.algebraMapSubmonoid C S
  let r := nativeActualFiniteProjectiveEndLocalization W V h T S' ringLoc modLoc fin proj
  have same : r.map.restrictScalars B = D.chartEndRestrictLinear a h := by
    apply LinearMap.ext
    intro f
    let L := D.chartEndFromTop f
    have reads := nativeActualEndLocalization_reads_atlasLocalEnd
      W V h S' ringLoc modLoc r L.val
    rw [L.property] at reads
    exact reads
  rw [← same]
  exact actualLocalizedModule_restrictBase S r.map r.localizes

#print axioms nativeActualAffineEndFace_localizes_over_base
end HigherReconstruction.D5ActualAffine
end
