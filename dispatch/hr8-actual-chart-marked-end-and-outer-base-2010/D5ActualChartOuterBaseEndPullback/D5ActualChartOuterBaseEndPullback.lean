import D5ActualOuterBaseEndPullbackAlg
import D5ActualChartModulePullbackEndRing
import D5ActualGlobalEndAlgebraScalar

/-! The actual original and target Γ(O) maps, as well as g.app(U),
enter the same local tensor comparison. The affine ring square and
the source/target section comparison are explicit data, not consequences
of sheaf freeness or a termwise adic-completion assertion. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]

structure NativeActualOuterRingSquare (g : Y ⟶ X) (U : X.Opens)
    (aX : B →+* chartRing (⊤ : X.Opens)) (aY : A →+* chartRing (⊤ : Y.Opens)) where
  coordinate :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra B R := (nativeActualOpenBaseScalar aX U).toAlgebra
    letI : Algebra R D := (g.app U).hom.toAlgebra
    (R ⊗[B] A) ≃ₐ[R] D
  reads_target :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra B R := (nativeActualOpenBaseScalar aX U).toAlgebra
    letI : Algebra R D := (g.app U).hom.toAlgebra
    ∀ a : A, coordinate ((1 : R) ⊗ₜ[B] a) = nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) a

namespace NativeActualChartModulePullback
variable {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

def actualOuterEndPullbackAlg
    (P : NativeActualChartModulePullback g U T T') (C : NativeActualOuterRingSquare g U aX aY)
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T)) :
    let EU := NativeActualEndOnOpen T U
    let EV := NativeActualEndOnOpen T' (g ⁻¹ᵁ U)
    letI : Algebra B EU := nativeActualEndOnOpenBaseAlgebra aX U T
    letI : Algebra A EV := nativeActualEndOnOpenBaseAlgebra aY (g ⁻¹ᵁ U) T'
    (A ⊗[B] EU) ≃ₐ[A] EV := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra B R := (nativeActualOpenBaseScalar aX U).toAlgebra
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Algebra A D := (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U)).toAlgebra
  letI : Module.Finite R (chartSections U T) := fin
  letI : Module.Projective R (chartSections U T) := proj
  letI : Algebra B (Module.End R (chartSections U T)) := nativeActualEndOnOpenBaseAlgebra aX U T
  letI : IsScalarTower B R (Module.End R (chartSections U T)) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact actualOuterBaseEndPullbackAlg C.coordinate P.comparison C.reads_target

theorem actualOuterEndPullbackAlg_tmul_same_sections
    (P : NativeActualChartModulePullback g U T T') (C : NativeActualOuterRingSquare g U aX aY)
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (a : A) (f : NativeActualEndOnOpen T U) (x : chartSections U T) :
    letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
    letI : Algebra A (NativeActualEndOnOpen T' (g ⁻¹ᵁ U)) := nativeActualEndOnOpenBaseAlgebra aY (g ⁻¹ᵁ U) T'
    P.actualOuterEndPullbackAlg C fin proj (a ⊗ₜ[B] f) (P.sections x) =
      nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) a • P.sections (f x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra B R := (nativeActualOpenBaseScalar aX U).toAlgebra
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Algebra A D := (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U)).toAlgebra
  letI : Module.Finite R (chartSections U T) := fin
  letI : Module.Projective R (chartSections U T) := proj
  letI : Algebra B (Module.End R (chartSections U T)) := nativeActualEndOnOpenBaseAlgebra aX U T
  letI : IsScalarTower B R (Module.End R (chartSections U T)) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have h := actualOuterBaseEndPullbackAlg_tmul C.coordinate P.comparison C.reads_target a f x
  rw [P.reads x, P.reads (f x)] at h
  exact h

#print axioms actualOuterEndPullbackAlg
#print axioms actualOuterEndPullbackAlg_tmul_same_sections
end NativeActualChartModulePullback
end HigherReconstruction.D5ActualAffine
end
