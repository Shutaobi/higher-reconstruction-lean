import Mathlib.LinearAlgebra.TensorProduct.Basis
import D5ActualRelativeSectionUnit

/-! Carry an actual ordered free frame through its specified scalar
extension. There is no independent target basis choice. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u v w z t
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type z} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
variable {I : Type t} {f : M →ₗ[R] N}

/-- The ordered basis induced by the given affine tensor isomorphism. -/
def actualScalarExtendedFrame (b : Module.Basis I R M) (h : IsBaseChange S f) :
    Module.Basis I S N :=
  (b.baseChange S).map h.equiv

theorem actualScalarExtendedFrame_apply
    (b : Module.Basis I R M) (h : IsBaseChange S f) (i : I) :
    actualScalarExtendedFrame b h i = f (b i) := by
  change h.equiv ((b.baseChange S) i) = _
  rw [Module.Basis.baseChange_apply, h.equiv_tmul, one_smul]

theorem actualScalarExtendedFrame_repr
    (b : Module.Basis I R M) (h : IsBaseChange S f) (x : M) (i : I) :
    (actualScalarExtendedFrame b h).repr (f x) i = algebraMap R S (b.repr x i) := by
  change (b.baseChange S).repr (h.equiv.symm (f x)) i = _
  have hx : h.equiv.symm (f x) = ((1 : S) ⊗ₜ[R] x) := by
    apply h.equiv.injective
    rw [LinearEquiv.apply_symm_apply, h.equiv_tmul, one_smul]
  rw [hx, Module.Basis.baseChange_repr_tmul]
  simp only [Algebra.smul_def, mul_one]

#print axioms actualScalarExtendedFrame_apply
#print axioms actualScalarExtendedFrame_repr
end HigherReconstruction.D5ActualAffine
end
