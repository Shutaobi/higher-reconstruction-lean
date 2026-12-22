import D5ActualRelativeSectionUnit
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! A frame on the actual old section module, and the true unit
certificate on its actual affine inverse, determine a frame of
the actual target section module. Its vectors are the images
of the old vectors under that unit, rather than a new frame. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I]

def pullbackFrame (η : NativeActualRelativeSectionUnit g T T')
    (W : X.Opens) (h : η.IsActualAffineBaseChange W)
    (F : chartSections W T ≃ₗ[X.presheaf.obj (op W)] (I → X.presheaf.obj (op W))) :
    chartSections (g ⁻¹ᵁ W) T' ≃ₗ[Y.presheaf.obj (op (g ⁻¹ᵁ W))]
      (I → Y.presheaf.obj (op (g ⁻¹ᵁ W))) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  exact (η.chartPullback W h).comparison.symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) F).trans
      (TensorProduct.piScalarRight R D D I))

theorem pullbackFrame_basisVector (η : NativeActualRelativeSectionUnit g T T')
    (W : X.Opens) (h : η.IsActualAffineBaseChange W)
    (F : chartSections W T ≃ₗ[X.presheaf.obj (op W)] (I → X.presheaf.obj (op W))) (i : I) :
    (η.pullbackFrame W h F).symm (Pi.single i (1 : Y.presheaf.obj (op (g ⁻¹ᵁ W)))) =
      η.nat.app (op W) (F.symm (Pi.single i (1 : X.presheaf.obj (op W)))) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  let P := η.chartPullback W h
  let z := F.symm (Pi.single i (1 : R))
  have read : P.comparison ((1 : D) ⊗ₜ[R] z) = η.nat.app (op W) z :=
    (P.reads z).trans (η.chartPullback_reads_unit W h z)
  apply (η.pullbackFrame W h F).injective
  rw [LinearEquiv.apply_symm_apply]
  change Pi.single i (1 : D) =
    TensorProduct.piScalarRight R D D I
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) F)
        (P.comparison.symm (η.nat.app (op W) z)))
  rw [← read, P.comparison.symm_apply_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]
  dsimp only [z]
  rw [F.apply_symm_apply,
    ← TensorProduct.piScalarRight_symm_single R D D I (1 : D) i,
    LinearEquiv.apply_symm_apply]

#print axioms pullbackFrame
#print axioms pullbackFrame_basisVector
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
