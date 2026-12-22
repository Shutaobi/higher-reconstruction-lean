import D5ActualRelativeSectionUnitAlongComposite

/-! The affine extension-of-scalars certificate composes for the
literal section units on nested inverse opens. In particular the
certificate of the composite does not have to be supplied again as
a separate external hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ Y}
variable {U : X.Modules} {V : Y.Modules} {T : Z.Modules}

theorem alongComposite_isActualAffineBaseChange
    (η : NativeActualRelativeSectionUnit g U V) (θ : NativeActualRelativeSectionUnit h V T)
    (W : X.Opens) (h₁ : η.IsActualAffineBaseChange W)
    (h₂ : θ.IsActualAffineBaseChange (g ⁻¹ᵁ W)) :
    (η.alongComposite θ).IsActualAffineBaseChange W := by
  let W' := g ⁻¹ᵁ W
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let S : CommRingCat.{u} := Y.presheaf.obj (op W')
  let A : CommRingCat.{u} := Z.presheaf.obj (op (h ⁻¹ᵁ W'))
  let N := chartSections W' V
  let O := chartSections (h ⁻¹ᵁ W') T
  let r : R →+* S := (g.app W).hom
  let s : S →+* A := (h.app W').hom
  let t : R →+* A := ((h ≫ g).app W).hom
  letI : Algebra R S := r.toAlgebra
  letI : Algebra S A := s.toAlgebra
  letI : Algebra R A := t.toAlgebra
  letI : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' (show t = s.comp r from rfl)
  letI : Module R N := Module.compHom N r
  letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module S O := Module.compHom O s
  letI : Module R O := Module.compHom O t
  letI : IsScalarTower S A O := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R A O := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R S O := ⟨fun x y z => by
    change s (r x * y) • z = (s (r x)) • (s y • z)
    rw [map_mul, mul_smul]⟩
  have H₁ : IsBaseChange S (η.sectionAt W) := h₁
  have H₂ : IsBaseChange A (θ.sectionAt W') := h₂
  have same :
      ((θ.sectionAt W').restrictScalars R).comp (η.sectionAt W) = (η.alongComposite θ).sectionAt W :=
    LinearMap.ext (fun _ => rfl)
  have H : IsBaseChange A (((θ.sectionAt W').restrictScalars R).comp (η.sectionAt W)) :=
    H₁.comp H₂
  rw [same] at H
  exact H

theorem transport_isActualAffineBaseChange
    {g₁ g₂ : Y ⟶ X} {U : X.Modules} {V : Y.Modules}
    (e : g₁ = g₂) (η : NativeActualRelativeSectionUnit g₁ U V)
    (W : X.Opens) (base : η.IsActualAffineBaseChange W) :
    ((e ▸ η) : NativeActualRelativeSectionUnit g₂ U V).IsActualAffineBaseChange W := by
  cases e
  exact base

#print axioms alongComposite_isActualAffineBaseChange
#print axioms transport_isActualAffineBaseChange
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
