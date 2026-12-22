import D5ActualChartModulePullbackEndRing
import D5ActualMarkedUnitSplitSheafReadback

/-! The genuine local End base change is forced by its values on
the original sections. In particular it carries the old e₀ to
the actual pullback projector when the *same* two split arrows
commute with the actual scheme and module section maps. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}

theorem actualEndPullbackAlg_agrees_of_original_sections
    (P : NativeActualChartModulePullback g U T T')
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (f : Module.End (X.presheaf.obj (op U)) (chartSections U T))
    (f' : Module.End (nativeActualPullbackRing g U) (chartSections (g ⁻¹ᵁ U) T'))
    (reads : ∀ x : chartSections U T, f' (P.sections x) = P.sections (f x)) :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] f) = f' := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  let e : D ⊗[R] chartSections U T ≃ₗ[D] chartSections (g ⁻¹ᵁ U) T' := P.comparison
  let c := P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] f)
  have atOriginal (x : chartSections U T) : c (e ((1 : D) ⊗ₜ[R] x)) = f' (e ((1 : D) ⊗ₜ[R] x)) := by
    change P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] f)
      (P.comparison ((1 : D) ⊗ₜ[R] x)) = f' (P.comparison ((1 : D) ⊗ₜ[R] x))
    rw [P.reads x, P.actualEndPullbackAlg_tmul_reads_original fin proj f x 1, one_smul, reads]
  change c = f'
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul d x =>
    have h : (d ⊗ₜ[R] x : D ⊗[R] chartSections U T) = d • ((1 : D) ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [h, map_smul, atOriginal]

theorem actualEndPullbackAlg_reads_marked_projector
    (P : NativeActualChartModulePullback g U T T')
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (j' : nativeStructureModule Y ⟶ T') (p' : T' ⟶ nativeStructureModule Y) (e₀' : T' ⟶ T')
    (mark : p ≫ j = e₀) (mark' : p' ≫ j' = e₀')
    (readJ : ∀ a : chartRing U,
      j'.val.app (op (g ⁻¹ᵁ U)) ((g.app U).hom a) = P.sections (j.val.app (op U) a))
    (readP : ∀ x : chartSections U T,
      p'.val.app (op (g ⁻¹ᵁ U)) (P.sections x) = (g.app U).hom (p.val.app (op U) x)) :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] evalLinear U T e₀) =
      evalLinear (g ⁻¹ᵁ U) T' e₀' := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  apply P.actualEndPullbackAlg_agrees_of_original_sections fin proj
  intro x
  rw [← mark, ← mark']
  change j'.val.app (op (g ⁻¹ᵁ U)) (p'.val.app (op (g ⁻¹ᵁ U)) (P.sections x)) =
    P.sections (j.val.app (op U) (p.val.app (op U) x))
  rw [readP, readJ]

#print axioms actualEndPullbackAlg_agrees_of_original_sections
#print axioms actualEndPullbackAlg_reads_marked_projector
end HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
end
