import D5ActualPullbackSectionsNatural

/-! The genuine semilinear unit on the section presheaf of the chosen T.
On one known affine preimage, an IsBaseChange certificate for this exact map
produces the unique comparison with tensor product, without supplying a
separately chosen comparison or asserting affine base change on all opens. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}}

structure NativeActualRelativeSectionUnit (g : Y ⟶ X) (T : X.Modules) (T' : Y.Modules) where
  nat : T.val.presheaf ⟶ nativeActualSectionsOnPreimages g T'
  smul_app : ∀ (W : X.Opens) (r : X.presheaf.obj (op W)) (x : chartSections W T),
    let act : chartRing (g ⁻¹ᵁ W) → chartSections (g ⁻¹ᵁ W) T' → chartSections (g ⁻¹ᵁ W) T' :=
      fun a z => a • z
    nat.app (op W) (r • x) = act ((g.app W).hom r) (nat.app (op W) x)

namespace NativeActualRelativeSectionUnit
variable {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g T T')

def sectionAt (W : X.Opens) :
    let R := X.presheaf.obj (op W)
    letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
      Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
    chartSections W T →ₗ[R] chartSections (g ⁻¹ᵁ W) T' := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  exact
    { toFun := fun x => η.nat.app (op W) x
      map_add' := fun x y => (η.nat.app (op W)).hom.map_add x y
      map_smul' := fun r x => η.smul_app W r x }

theorem sectionAt_apply (W : X.Opens) (x : chartSections W T) :
    η.sectionAt W x = η.nat.app (op W) x := rfl

def IsActualAffineBaseChange (W : X.Opens) : Prop :=
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  IsBaseChange D (η.sectionAt W)

def chartPullback (W : X.Opens) (h : η.IsActualAffineBaseChange W) :
    NativeActualChartModulePullback g W T T' := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hc : IsBaseChange D (η.sectionAt W) := h
  refine ⟨η.sectionAt W, hc.equiv, ?_⟩
  change ∀ z : chartSections W T, hc.equiv ((1 : D) ⊗ₜ[R] z) = η.sectionAt W z
  intro z
  simpa only [one_smul] using hc.equiv_tmul (1 : D) z

theorem chartPullback_reads_unit (W : X.Opens) (h : η.IsActualAffineBaseChange W)
    (x : chartSections W T) :
    (η.chartPullback W h).sections x = η.nat.app (op W) x := rfl

#print axioms sectionAt_apply
#print axioms chartPullback
#print axioms chartPullback_reads_unit
end NativeActualRelativeSectionUnit
end HigherReconstruction.D5ActualAffine
end
