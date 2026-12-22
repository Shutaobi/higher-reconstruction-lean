import D5ActualChartEndPullbackMark
import D5ActualChartOuterBaseEndScaled

/-! The outer A base change sends 1⊗e₀ to the same pulled-back
projector, on the actual local section module, when the original
inclusion and projection commute with the true section map. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem actualOuterEndPullbackAlg_on_markedProjector
    (P : NativeActualChartModulePullback g U T T') (C : NativeActualOuterRingSquare g U aX aY)
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (j' : nativeStructureModule Y ⟶ T') (p' : T' ⟶ nativeStructureModule Y) (e₀' : T' ⟶ T')
    (mark : p ≫ j = e₀) (mark' : p' ≫ j' = e₀')
    (readJ : ∀ a : chartRing U,
      j'.val.app (op (g ⁻¹ᵁ U)) ((g.app U).hom a) = P.sections (j.val.app (op U) a))
    (readP : ∀ x : chartSections U T,
      p'.val.app (op (g ⁻¹ᵁ U)) (P.sections x) = (g.app U).hom (p.val.app (op U) x)) :
    letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
    P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] evalLinear U T e₀) =
      evalLinear (g ⁻¹ᵁ U) T' e₀' := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
  have outer := P.actualOuterEndPullbackAlg_tmul_eq_scaled_local C fin proj (1 : A) (evalLinear U T e₀)
  let d : D := nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) (1 : A)
  let e₁ : Module.End D (chartSections (g ⁻¹ᵁ U) T') :=
    P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] evalLinear U T e₀)
  have unit : d = (1 : D) := map_one _
  have outerUnit : P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] evalLinear U T e₀) = e₁ :=
    outer.trans ((congrArg (fun c : D => c • e₁) unit).trans (one_smul D e₁))
  exact outerUnit.trans
    (P.actualEndPullbackAlg_reads_marked_projector fin proj j p e₀ j' p' e₀' mark mark' readJ readP)

#print axioms actualOuterEndPullbackAlg_on_markedProjector
end HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
end
