import D5ActualChartOuterBaseEndMarked

/-! The actual local endomorphism base change sends the original
section (x) through the same lifted operator.  No lift for the
endomorphism, choice of target mark or auxiliary module is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem actualOuterEndPullbackAlg_tmul_one_reads_section
    (P : NativeActualChartModulePullback g U T T')
    (C : NativeActualOuterRingSquare g U aX aY)
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (f : NativeActualEndOnOpen T U) (x : chartSections U T) :
    letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
    P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] f) (P.sections x) =
      P.sections (f x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
  let lifted : Module.End D (chartSections (g ⁻¹ᵁ U) T') :=
    P.actualEndPullbackAlg fin proj ((1 : D) ⊗ₜ[R] f)
  have outer : P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] f) =
      (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) (1 : A) : D) • lifted :=
    P.actualOuterEndPullbackAlg_tmul_eq_scaled_local C fin proj (1 : A) f
  have unit : (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) (1 : A) : D) = (1 : D) := map_one _
  have outer' : P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] f) = lifted :=
    outer.trans (by rw [unit, one_smul])
  change P.actualOuterEndPullbackAlg C fin proj ((1 : A) ⊗ₜ[B] f) (P.sections x) = _
  rw [outer']
  simpa only [one_smul] using P.actualEndPullbackAlg_tmul_reads_original fin proj f x (1 : D)

#print axioms actualOuterEndPullbackAlg_tmul_one_reads_section
end HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
end
