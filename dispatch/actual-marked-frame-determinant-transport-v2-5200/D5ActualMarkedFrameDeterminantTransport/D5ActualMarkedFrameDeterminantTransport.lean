import D5ActualScalarExtendedOverlapFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The determinant transition of two ordered frames on the same
overlap commutes with the prescribed scalar map, not merely with some
abstract change of coordinates of the target module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w z t
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type z} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
variable {I : Type t} {f : M →ₗ[R] N}

/-- Columns are the second frame in the coordinates of the first. -/
def actualOrderedFrameTransition (b c : Module.Basis I R M) : Matrix I I R :=
  Matrix.of fun i j => b.repr (c j) i

theorem actualOrderedFrameTransition_baseChange
    (b c : Module.Basis I R M) (h : IsBaseChange S f) :
    actualOrderedFrameTransition (actualScalarExtendedFrame b h) (actualScalarExtendedFrame c h) =
      (actualOrderedFrameTransition b c).map (fun x => algebraMap R S x) := by
  apply Matrix.ext
  intro i j
  change (actualScalarExtendedFrame b h).repr (actualScalarExtendedFrame c h j) i =
    algebraMap R S (b.repr (c j) i)
  rw [actualScalarExtendedFrame_apply, actualScalarExtendedFrame_repr]

theorem actualOrderedFrameTransition_det_baseChange [Fintype I] [DecidableEq I]
    (b c : Module.Basis I R M) (h : IsBaseChange S f) :
    (actualOrderedFrameTransition (actualScalarExtendedFrame b h) (actualScalarExtendedFrame c h)).det =
      algebraMap R S (actualOrderedFrameTransition b c).det := by
  rw [actualOrderedFrameTransition_baseChange b c h]
  exact ((algebraMap R S).map_det (actualOrderedFrameTransition b c)).symm

#print axioms actualOrderedFrameTransition_baseChange
#print axioms actualOrderedFrameTransition_det_baseChange
end HigherReconstruction.D5ActualAffine
end
