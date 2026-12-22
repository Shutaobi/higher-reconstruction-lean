import D5ActualChartEndPullbackMark
import D5ActualChartOuterBaseEndScaled
import D5ActualStructurePullbackTopNatural

/-! On the actual inverse chart, 1⊗ of multiplication by a global
structure section of X becomes multiplication by the genuine
g.appTop section on Y. This is the accurate target Γ(O) action,
and can be combined with the independent actual marked e₀ read. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem actualOuterEndPullbackAlg_on_global_scalar
    (P : NativeActualChartModulePullback g U T T') (C : NativeActualOuterRingSquare g U aX aY)
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (r : chartRing (⊤ : X.Opens)) :
    letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
    P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] evalLinear U T (nativeActualGlobalEnd_scalar T r)) =
      evalLinear (g ⁻¹ᵁ U) T' (nativeActualGlobalEnd_scalar T' (g.appTop.hom r)) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
  let f := evalLinear U T (nativeActualGlobalEnd_scalar T r)
  have outer := P.actualOuterEndPullbackAlg_tmul_eq_scaled_local C fin proj (1 : A) f
  let d : D := nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) (1 : A)
  let f₁ : Module.End D (chartSections (g ⁻¹ᵁ U) T') := P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] f)
  have unit : d = (1 : D) := map_one _
  have outerUnit : P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] f) = f₁ :=
    outer.trans ((congrArg (fun c : D => c • f₁) unit).trans (one_smul D f₁))
  rw [outerUnit]
  apply P.actualEndPullbackAlg_agrees_of_original_sections fin proj
  intro x
  let rU : R := nativeActualOpenRingRestriction ⊤ U le_top r
  let rV : D := nativeActualOpenRingRestriction ⊤ (g ⁻¹ᵁ U) le_top (g.appTop.hom r)
  have q : (g.app U).hom rU = rV := nativeActualStructurePullback_top_restriction g U r
  letI : Module R (chartSections (g ⁻¹ᵁ U) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ U) T') (g.app U).hom
  have read := (P.sections).map_smul rU x
  change P.sections (rU • x) = ((g.app U).hom rU : D) • P.sections x at read
  calc
    _ = rV • P.sections x := nativeActualGlobalEnd_scalar_reads T' (g.appTop.hom r) (g ⁻¹ᵁ U) (P.sections x)
    _ = _ := (congrArg (fun d : D => d • P.sections x) q).symm.trans
      (read.symm.trans (congrArg P.sections (nativeActualGlobalEnd_scalar_reads T r U x).symm))

#print axioms actualOuterEndPullbackAlg_on_global_scalar
end HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
end
