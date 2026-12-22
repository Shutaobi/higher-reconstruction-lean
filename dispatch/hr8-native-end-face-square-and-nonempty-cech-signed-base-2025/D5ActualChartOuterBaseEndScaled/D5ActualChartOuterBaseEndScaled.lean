import D5ActualChartOuterBaseEndPullback

/-! A pure tensor in the actual A-base-changed End algebra is the
actual target scalar times the canonical local pullback of the same
endomorphism. This separates the two checks used on a real Čech face. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem actualOuterEndPullbackAlg_tmul_eq_scaled_local
    (P : NativeActualChartModulePullback g U T T') (C : NativeActualOuterRingSquare g U aX aY)
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (a : A) (f : NativeActualEndOnOpen T U) :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
    let d : D := nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) a
    P.actualOuterEndPullbackAlg C fin proj (a ⊗ₜ[B] f) =
      d • P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] f) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra B R := (nativeActualOpenBaseScalar aX U).toAlgebra
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Algebra A D := (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U)).toAlgebra
  letI : Module.Finite R (chartSections U T) := fin
  letI : Module.Projective R (chartSections U T) := proj
  letI : Algebra B (Module.End R (chartSections U T)) := nativeActualEndOnOpenBaseAlgebra aX U T
  letI : IsScalarTower B R (Module.End R (chartSections U T)) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let d : D := nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) a
  change actualProjectiveEndPullbackAlg P.comparison (actualTensorBaseInterchange C.coordinate (a ⊗ₜ[B] f)) =
    d • actualProjectiveEndPullbackAlg P.comparison ((1 : D) ⊗ₜ[R] f)
  rw [actualTensorBaseInterchange_tmul, C.reads_target]
  have h : (d ⊗ₜ[R] f : D ⊗[R] NativeActualEndOnOpen T U) = d • ((1 : D) ⊗ₜ[R] f) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change actualProjectiveEndPullbackAlg P.comparison (d ⊗ₜ[R] f) = _
  rw [h, map_smul]

#print axioms actualOuterEndPullbackAlg_tmul_eq_scaled_local
end HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
end
