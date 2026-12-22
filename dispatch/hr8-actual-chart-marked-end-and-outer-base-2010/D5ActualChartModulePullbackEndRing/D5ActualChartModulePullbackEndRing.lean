import D5ActualProjectiveEndPullbackRing
import D5ActualChartModulePullbackEndRead

/-! The true End algebra of an actual pullback chart is the base
change of its finite-projective End algebra through the literal
scheme app(U). The pure tensor formula uses the same section map
of the same two sheaves. No assertion about completed Γ is assumed. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Opens} {T : X.Modules} {T' : Y.Modules}

def actualEndPullbackAlg (P : NativeActualChartModulePullback g U T T')
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T)) :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    (D ⊗[R] Module.End R (chartSections U T)) ≃ₐ[D] Module.End D (chartSections (g ⁻¹ᵁ U) T') := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Module.Finite R (chartSections U T) := fin
  letI : Module.Projective R (chartSections U T) := proj
  exact actualProjectiveEndPullbackAlg P.comparison

theorem actualEndPullbackAlg_tmul_reads_original (P : NativeActualChartModulePullback g U T T')
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (f : Module.End (X.presheaf.obj (op U)) (chartSections U T))
    (x : chartSections U T) (d : nativeActualPullbackRing g U) :
    let R := X.presheaf.obj (op U)
    let D := nativeActualPullbackRing g U
    letI : Algebra R D := (g.app U).hom.toAlgebra
    P.actualEndPullbackAlg fin proj (d ⊗ₜ[R] f) (P.sections x) = d • P.sections (f x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Module.Finite R (chartSections U T) := fin
  letI : Module.Projective R (chartSections U T) := proj
  have h := actualProjectiveEndPullbackAlg_tmul P.comparison d f x
  rw [P.reads x, P.reads (f x)] at h
  exact h

#print axioms actualEndPullbackAlg
#print axioms actualEndPullbackAlg_tmul_reads_original
end HigherReconstruction.D5ActualAffine.NativeActualChartModulePullback
end
