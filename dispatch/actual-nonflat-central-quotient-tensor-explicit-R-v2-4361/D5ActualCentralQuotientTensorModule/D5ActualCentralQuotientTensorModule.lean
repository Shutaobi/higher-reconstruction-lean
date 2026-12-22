import HigherReconstruction.HCScalars
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Each actual Čech term reduces by the ordinary scalar tensor to its
principal time quotient. This is the module version (not an additional
algebra axiom) with a literal 1⊗ read, even for nonflat central scalars. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open scoped TensorProduct
open TensorProduct LinearMap
universe u
variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]

def actualCutTensorMap : M →ₗ[R] S ⊗[R] M :=
  TensorProduct.mk R S M (1 : S)

private theorem actualCutScalar_exact (p : FibreMap R S) (hp : algebraMap R S = p.q) :
    Function.Exact (LinearMap.lsmul R R p.t) (Algebra.linearMap R S) := by
  intro x
  change algebraMap R S x = 0 ↔ ∃ y, p.t * y = x
  rw [hp]
  exact p.ker x

private theorem actualCutScalar_onto (p : FibreMap R S) (hp : algebraMap R S = p.q) :
    Function.Surjective (Algebra.linearMap R S) := by
  change Function.Surjective (algebraMap R S)
  rw [hp]
  exact p.onto

private theorem actualCutTensor_read (z : R ⊗[R] M) :
    (Algebra.linearMap R S).rTensor M z =
      actualCutTensorMap (R := R) (S := S) (M := M) (TensorProduct.lid R M z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul r x =>
    change (algebraMap R S r) ⊗ₜ[R] x = (1 : S) ⊗ₜ[R] (r • x)
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

private theorem actualCutTensor_scale (t : R) (z : R ⊗[R] M) :
    TensorProduct.lid R M ((LinearMap.lsmul R R t).rTensor M z) =
      t • TensorProduct.lid R M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul r x =>
    change (t * r) • x = t • r • x
    rw [mul_smul]

theorem actualCutTensorMap_surjective (p : FibreMap R S) (hp : algebraMap R S = p.q) :
    Function.Surjective (actualCutTensorMap (R := R) (S := S) (M := M)) := by
  intro z
  obtain ⟨v, hv⟩ := LinearMap.rTensor_surjective M (actualCutScalar_onto p hp) z
  exact ⟨TensorProduct.lid R M v, (actualCutTensor_read v).symm.trans hv⟩

theorem actualCutTensorMap_kernel (p : FibreMap R S) (hp : algebraMap R S = p.q) (x : M) :
    actualCutTensorMap (R := R) (S := S) (M := M) x = 0 ↔ ∃ y, p.t • y = x := by
  have h := rTensor_exact M (actualCutScalar_exact p hp) (actualCutScalar_onto p hp)
  have e := h ((1 : R) ⊗ₜ[R] x)
  rw [actualCutTensor_read] at e
  have es : TensorProduct.lid R M ((1 : R) ⊗ₜ[R] x) = x := one_smul R x
  rw [es] at e
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := e.mp hx
    exact ⟨TensorProduct.lid R M z,
      (actualCutTensor_scale p.t z).symm.trans ((congrArg (TensorProduct.lid R M) hz).trans es)⟩
  · rintro ⟨y, rfl⟩
    apply e.mpr
    refine ⟨(1 : R) ⊗ₜ[R] y, (TensorProduct.lid R M).injective ?_⟩
    rw [actualCutTensor_scale]
    simp

def actualCutQuotientToTensor (p : FibreMap R S) (hp : algebraMap R S = p.q) :
    Mod p.t M →ₗ[R] S ⊗[R] M :=
  (multiples p.t M).liftQ (actualCutTensorMap (R := R) (S := S) (M := M))
    (fun x hx => (actualCutTensorMap_kernel p hp x).mpr hx)

theorem actualCutQuotientToTensor_reads (p : FibreMap R S) (hp : algebraMap R S = p.q) (x : M) :
    actualCutQuotientToTensor p hp (reduce p.t M x) = (1 : S) ⊗ₜ[R] x := rfl

def actualCutQuotientEquivTensor (p : FibreMap R S) (hp : algebraMap R S = p.q) :
    Mod p.t M ≃ₗ[R] S ⊗[R] M :=
  LinearEquiv.ofBijective (actualCutQuotientToTensor p hp) (by
    constructor
    · intro a b eq
      obtain ⟨x, rfl⟩ := onto p.t M a
      obtain ⟨y, rfl⟩ := onto p.t M b
      change actualCutTensorMap (R := R) (S := S) (M := M) x = actualCutTensorMap (R := R) (S := S) (M := M) y at eq
      have hz : actualCutTensorMap (R := R) (S := S) (M := M) (x - y) = 0 := by rw [map_sub, eq, sub_self]
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (zero p.t _).mpr ((actualCutTensorMap_kernel p hp (x - y)).mp hz)
    · intro z
      obtain ⟨a, ha⟩ := actualCutTensorMap_surjective (M := M) p hp z
      exact ⟨reduce p.t M a, ha⟩)

theorem actualCutQuotientEquivTensor_reads (p : FibreMap R S) (hp : algebraMap R S = p.q) (x : M) :
    actualCutQuotientEquivTensor p hp (reduce p.t M x) = (1 : S) ⊗ₜ[R] x :=
  actualCutQuotientToTensor_reads p hp x

#print axioms actualCutTensorMap_surjective
#print axioms actualCutTensorMap_kernel
#print axioms actualCutQuotientEquivTensor_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
