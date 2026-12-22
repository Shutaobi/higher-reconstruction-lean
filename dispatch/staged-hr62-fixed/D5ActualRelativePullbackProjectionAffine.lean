import D5ActualRelativePullbackUnitInclusion

/-! The original projection p:T→O has a unique actual affine pullback
when the same η on that open is an IsBaseChange map. This is not a
new direct-sum splitting. Its normalization against the transported
inclusion follows from the original splitting. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g T T')

def pulledProjectionOnAffine
    (W : X.Opens) (h : η.IsActualAffineBaseChange W) (p : T ⟶ nativeStructureModule X) :
    let D : CommRingCat.{u} := nativeActualPullbackRing g W
    chartSections (g ⁻¹ᵁ W) T' →ₗ[D] D := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h' : IsBaseChange D (η.sectionAt W) := h
  let q : chartSections W T →ₗ[R] D := (Algebra.linearMap R D).comp (p.val.app (op W)).hom
  exact h'.lift q

theorem pulledProjectionOnAffine_reads
    (W : X.Opens) (h : η.IsActualAffineBaseChange W) (p : T ⟶ nativeStructureModule X)
    (x : chartSections W T) :
    η.pulledProjectionOnAffine W h p (η.nat.app (op W) x) =
      (g.app W).hom (p.val.app (op W) x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h' : IsBaseChange D (η.sectionAt W) := h
  let q : chartSections W T →ₗ[R] D := (Algebra.linearMap R D).comp (p.val.app (op W)).hom
  exact h'.lift_eq q x

theorem pulledProjectionOnAffine_unique
    (W : X.Opens) (h : η.IsActualAffineBaseChange W) (p : T ⟶ nativeStructureModule X)
    (q : chartSections (g ⁻¹ᵁ W) T' →ₗ[nativeActualPullbackRing g W] nativeActualPullbackRing g W)
    (reads : ∀ x : chartSections W T, q (η.nat.app (op W) x) = (g.app W).hom (p.val.app (op W) x)) :
    q = η.pulledProjectionOnAffine W h p := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h' : IsBaseChange D (η.sectionAt W) := h
  refine h'.algHom_ext q (η.pulledProjectionOnAffine W h p) ?_
  intro x
  change q (η.nat.app (op W) x) = η.pulledProjectionOnAffine W h p (η.nat.app (op W) x)
  rw [η.pulledProjectionOnAffine_reads W h p x]
  exact reads x

theorem pulledProjectionOnAffine_normalizes_original_unit
    (W : X.Opens) (h : η.IsActualAffineBaseChange W)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    η.pulledProjectionOnAffine W h p
      ((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W)) (1 : chartRing (g ⁻¹ᵁ W))) = 1 := by
  have hs := congrArg (fun f : nativeStructureModule X ⟶ nativeStructureModule X =>
    f.val.app (op W) (1 : chartRing W)) split
  change p.val.app (op W) (j.val.app (op W) (1 : chartRing W)) = (1 : chartRing W) at hs
  rw [η.pulledUnitInclusion_reads_one, η.pulledProjectionOnAffine_reads, hs, map_one]

#print axioms pulledProjectionOnAffine
#print axioms pulledProjectionOnAffine_reads
#print axioms pulledProjectionOnAffine_unique
#print axioms pulledProjectionOnAffine_normalizes_original_unit
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
