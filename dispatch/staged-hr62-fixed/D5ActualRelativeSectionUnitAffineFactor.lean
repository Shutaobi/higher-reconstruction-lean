import D5ActualRelativeAffineUnitAlongComposite

/-! Cancel the first affine tensor comparison for the literal
successive section units. This is the converse, in the last leg,
to composition of the exact affine tensor certificates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ Y}
variable {U : X.Modules} {V : Y.Modules} {T : Z.Modules}

theorem isActualAffineBaseChange_of_alongComposite
    (η : NativeActualRelativeSectionUnit g U V) (θ : NativeActualRelativeSectionUnit h V T)
    (W : X.Opens) (h₁ : η.IsActualAffineBaseChange W)
    (hc : (η.alongComposite θ).IsActualAffineBaseChange W) :
    θ.IsActualAffineBaseChange (g ⁻¹ᵁ W) := by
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
  have same :
      ((θ.sectionAt W').restrictScalars R).comp (η.sectionAt W) = (η.alongComposite θ).sectionAt W :=
    LinearMap.ext (fun _ => rfl)
  have H : IsBaseChange A (((θ.sectionAt W').restrictScalars R).comp (η.sectionAt W)) := by
    rw [same]
    exact hc
  have H₂ : IsBaseChange A (θ.sectionAt W') := IsBaseChange.of_comp H₁ H
  exact H₂

#print axioms isActualAffineBaseChange_of_alongComposite
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
