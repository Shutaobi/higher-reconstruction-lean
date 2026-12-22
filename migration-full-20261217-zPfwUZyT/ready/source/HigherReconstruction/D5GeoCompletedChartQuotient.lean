import HigherReconstruction.HCScalars
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Right-exact **module** reduction, also for positive cochain terms
which have no algebra structure. Works without R-flatness. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.ChartTerm
open scoped TensorProduct
open TensorProduct LinearMap
universe u
variable {R S P Q : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (f : FibreMap R S) (hf : algebraMap R S = f.q)

include hf in
private theorem scalar_exact :
    Function.Exact (LinearMap.lsmul R R f.t) (Algebra.linearMap R S) := by
  intro x
  change algebraMap R S x = 0 ↔ ∃ y, f.t * y = x
  rw [hf]
  exact f.ker x

include hf in
private theorem scalar_onto : Function.Surjective (Algebra.linearMap R S) := by
  change Function.Surjective (algebraMap R S)
  rw [hf]
  exact f.onto

def moduleReduction : P →ₗ[R] (S ⊗[R] P) :=
  TensorProduct.mk R S P 1

theorem moduleReduction_apply (x : P) :
    moduleReduction (R:=R) (S:=S) x = (1 : S) ⊗ₜ x := rfl

private theorem tensor_read (z : R ⊗[R] P) :
    (Algebra.linearMap R S).rTensor P z =
      moduleReduction (R:=R) (S:=S) (TensorProduct.lid R P z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul r x =>
    change (algebraMap R S r) ⊗ₜ[R] x = (1:S) ⊗ₜ[R] (r • x)
    rw [←TensorProduct.smul_tmul, Algebra.smul_def,mul_one]

omit [Algebra R S] in
private theorem tensor_scale (z : R ⊗[R] P) :
    TensorProduct.lid R P ((LinearMap.lsmul R R f.t).rTensor P z) =
      f.t • TensorProduct.lid R P z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | tmul r x =>
    change (f.t * r) • x = f.t • r • x
    rw [mul_smul]

include hf in
theorem moduleReduction_surj : Function.Surjective (moduleReduction (R:=R) (S:=S) (P:=P)) := by
  intro z
  obtain ⟨v,hv⟩ := LinearMap.rTensor_surjective P (scalar_onto f hf) z
  exact ⟨TensorProduct.lid R P v,(tensor_read v).symm.trans hv⟩

include hf in
theorem moduleReduction_kernel (x : P) :
    moduleReduction (R:=R) (S:=S) x = 0 ↔ ∃ y, f.t • y = x := by
  have h := rTensor_exact P (scalar_exact f hf) (scalar_onto f hf)
  have e := h ((1:R) ⊗ₜ[R] x)
  change _ = 0 ↔ ∃ y, f.t • y = x
  rw [tensor_read] at e
  have es : TensorProduct.lid R P ((1:R) ⊗ₜ[R] x) = x := one_smul R x
  rw [es] at e
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := e.mp hx
    exact ⟨TensorProduct.lid R P z, (tensor_scale f z).symm.trans ((congrArg (TensorProduct.lid R P) hz).trans es)⟩
  · rintro ⟨y,rfl⟩
    apply e.mpr
    refine ⟨(1:R) ⊗ₜ[R] y,(TensorProduct.lid R P).injective ?_⟩
    rw [tensor_scale]
    simp


def factor (f : FibreMap R S) (hf : algebraMap R S = f.q) (P : Type u)
    [AddCommGroup P] [Module R P] : Mod f.t P →ₗ[R] S ⊗[R] P :=
  (multiples f.t P).liftQ moduleReduction (by
    intro x hx
    rw [LinearMap.mem_ker,moduleReduction_kernel f hf]
    exact hx)

theorem factor_apply (x : P) :
    factor f hf P (reduce f.t P x) = (1:S) ⊗ₜ[R] x := rfl

def quotient (P : Type u) [AddCommGroup P] [Module R P] :
    Mod f.t P ≃ₗ[R] S ⊗[R] P := by
  apply LinearEquiv.ofBijective (factor f hf P)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := onto _ _ z
    exact (zero _ _).mpr ((moduleReduction_kernel f hf x).mp hz)
  · intro z
    obtain ⟨x,hx⟩ := moduleReduction_surj (P:=P) f hf z
    exact ⟨reduce _ _ x,hx⟩

theorem quotient_apply (x : P) :
    quotient f hf P (reduce f.t P x) = (1:S) ⊗ₜ[R] x := rfl

theorem quotient_natural (d : P →ₗ[R] Q) (x : Mod f.t P) :
    quotient f hf Q (cut f.t d x) = d.baseChange S (quotient f hf P x) := by
  obtain ⟨y,rfl⟩ := onto _ _ x
  rw [cut_apply,quotient_apply,quotient_apply,LinearMap.baseChange_tmul]

#print axioms moduleReduction_kernel
#print axioms moduleReduction_surj
#print axioms quotient
#print axioms quotient_apply
#print axioms quotient_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.ChartTerm
