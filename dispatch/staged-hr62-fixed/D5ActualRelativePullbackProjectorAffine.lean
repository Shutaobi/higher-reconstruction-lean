import D5ActualRelativePullbackProjectionAffine
import D5ActualChartOuterBaseEndPullback

/-! The actual pullback of the original marked e₀ is the transported
inclusion composed with the unique affine pullback of the original
projection. This does not assume the existence of a target global
projection, or postulate a target marked projector. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable (η : NativeActualRelativeSectionUnit g T T')

theorem chartPullback_reads_original_projector
    (W : X.Opens) (h : η.IsActualAffineBaseChange W)
    (C : NativeActualOuterRingSquare g W aX aY)
    (fin : Module.Finite (X.presheaf.obj (op W)) (chartSections W T))
    (proj : Module.Projective (X.presheaf.obj (op W)) (chartSections W T))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (mark : p ≫ j = e₀) :
    letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra aX W T
    (η.chartPullback W h).actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] evalLinear W T e₀) =
      ((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))).hom.comp (η.pulledProjectionOnAffine W h p) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T') (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra aX W T
  let PU := η.chartPullback W h
  have base : IsBaseChange D (η.sectionAt W) := h
  refine base.algHom_ext _ _ ?_
  intro x
  have eread := PU.actualOuterEndPullbackAlg_tmul_same_sections C fin proj (1 : A) (evalLinear W T e₀) x
  rw [map_one, one_smul] at eread
  have orig := congrArg (fun e : End T => evalLinear W T e x) mark
  change j.val.app (op W) (p.val.app (op W) x) = evalLinear W T e₀ x at orig
  change PU.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] evalLinear W T e₀) (PU.sections x) =
    (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))
      (η.pulledProjectionOnAffine W h p (η.nat.app (op W) x))
  calc
    _ = PU.sections (evalLinear W T e₀ x) := eread
    _ = η.nat.app (op W) (evalLinear W T e₀ x) := η.chartPullback_reads_unit W h _
    _ = η.nat.app (op W) (j.val.app (op W) (p.val.app (op W) x)) :=
      congrArg (fun z : chartSections W T => η.nat.app (op W) z) orig.symm
    _ = (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom (p.val.app (op W) x)) :=
      (η.pulledUnitInclusion_reads j W (p.val.app (op W) x)).symm
    _ = _ := congrArg
      (fun d : D => (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W)) d)
      (η.pulledProjectionOnAffine_reads W h p x).symm

#print axioms chartPullback_reads_original_projector
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
