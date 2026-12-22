import D5ActualRelativeSectionUnit
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! On a genuine pulled affine chart the pullback of the unit
section gives the canonical basis of the same target section module
when the source is the original structure module. This retains the
chosen relative section unit, including on the nonflat central cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {M : Y.Modules}

def unitBasisAt
    (η : NativeActualRelativeSectionUnit g (nativeStructureModule X) M)
    (W : X.Opens) (h : η.IsActualAffineBaseChange W) :
    nativeActualPullbackRing g W ≃ₗ[nativeActualPullbackRing g W] chartSections (g ⁻¹ᵁ W) M := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  let unit : D ≃ₗ[D] (D ⊗[R] chartSections W (nativeStructureModule X)) :=
    (TensorProduct.AlgebraTensorModule.rid R D D).symm
  exact unit.trans (η.chartPullback W h).comparison

theorem unitBasisAt_one
    (η : NativeActualRelativeSectionUnit g (nativeStructureModule X) M)
    (W : X.Opens) (h : η.IsActualAffineBaseChange W) :
    η.unitBasisAt W h (1 : nativeActualPullbackRing g W) =
      η.nat.app (op W) (1 : chartRing W) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  change (η.chartPullback W h).comparison ((1 : D) ⊗ₜ[R] (1 : chartRing W)) = _
  exact ((η.chartPullback W h).reads (1 : chartRing W)).trans
    (η.chartPullback_reads_unit W h (1 : chartRing W))

theorem unitBasisAt_reads
    (η : NativeActualRelativeSectionUnit g (nativeStructureModule X) M)
    (W : X.Opens) (h : η.IsActualAffineBaseChange W) (f : nativeActualPullbackRing g W) :
    η.unitBasisAt W h f = f • η.nat.app (op W) (1 : chartRing W) := by
  calc
    _ = η.unitBasisAt W h (f • (1 : nativeActualPullbackRing g W)) :=
      congrArg (η.unitBasisAt W h) (mul_one f).symm
    _ = _ := by rw [map_smul, unitBasisAt_one]

#print axioms unitBasisAt_one
#print axioms unitBasisAt_reads
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
