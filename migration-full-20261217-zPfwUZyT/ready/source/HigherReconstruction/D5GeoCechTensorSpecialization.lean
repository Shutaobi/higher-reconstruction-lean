import HigherReconstruction.D5GeoCechOnColumns
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Actual central reduction of a noncommutative algebra is 1⊗-, with
kernel exactly tΓ; no flatness over the parameter ring is needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open scoped TensorProduct
open TensorProduct LinearMap
universe u
variable {R S Γ Δ : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Ring Γ] [Algebra R Γ] [Ring Δ] [Algebra S Δ]

variable (f : FibreMap R S) (hf : algebraMap R S = f.q)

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

def tensorReduction : Γ →+* (S ⊗[R] Γ) :=
  Algebra.TensorProduct.includeRight.toRingHom

theorem tensorReduction_apply (x : Γ) :
    tensorReduction (R:=R) (S:=S) x = (1 : S) ⊗ₜ x := rfl

private theorem tensor_read (z : R ⊗[R] Γ) :
    (Algebra.linearMap R S).rTensor Γ z =
      tensorReduction (R:=R) (S:=S) (TensorProduct.lid R Γ z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul r x =>
    change (algebraMap R S r) ⊗ₜ[R] x = (1:S) ⊗ₜ[R] (r • x)
    rw [←TensorProduct.smul_tmul, Algebra.smul_def,mul_one]

omit [Algebra R S] in
private theorem tensor_scale (z : R ⊗[R] Γ) :
    TensorProduct.lid R Γ ((LinearMap.lsmul R R f.t).rTensor Γ z) =
      f.t • TensorProduct.lid R Γ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | tmul r x =>
    change (f.t * r) • x = f.t • r • x
    rw [mul_smul]

include hf in
theorem tensorReduction_surj : Function.Surjective (tensorReduction (R:=R) (S:=S) (Γ:=Γ)) := by
  intro z
  obtain ⟨v,hv⟩ := LinearMap.rTensor_surjective Γ (scalar_onto f hf) z
  exact ⟨TensorProduct.lid R Γ v,(tensor_read v).symm.trans hv⟩

include hf in
theorem tensorReduction_kernel (x : Γ) :
    tensorReduction (R:=R) (S:=S) x = 0 ↔ ∃ y, f.t • y = x := by
  have h := rTensor_exact Γ (scalar_exact f hf) (scalar_onto f hf)
  have e := h ((1:R) ⊗ₜ[R] x)
  change _ = 0 ↔ ∃ y, f.t • y = x
  rw [tensor_read] at e
  have es : TensorProduct.lid R Γ ((1:R) ⊗ₜ[R] x) = x := one_smul R x
  rw [es] at e
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := e.mp hx
    exact ⟨TensorProduct.lid R Γ z, (tensor_scale f z).symm.trans ((congrArg (TensorProduct.lid R Γ) hz).trans es)⟩
  · rintro ⟨y,rfl⟩
    apply e.mpr
    refine ⟨(1:R) ⊗ₜ[R] y,(TensorProduct.lid R Γ).injective ?_⟩
    rw [tensor_scale]
    simp

def MarkedSpecialization.ofTensor (e : (S ⊗[R] Γ) ≃ₐ[S] Δ) :
    MarkedSpecialization (Γ:=Γ) (Δ:=Δ) f where
  red := e.toRingEquiv.toRingHom.comp tensorReduction
  scalars r := by
    change e ((1:S) ⊗ₜ[R] (algebraMap R Γ r)) = _
    rw [show algebraMap R Γ r = r • (1:Γ) by rw [Algebra.smul_def,mul_one],
      ←TensorProduct.smul_tmul,Algebra.smul_def,mul_one,hf]
    exact e.commutes _
  onto := e.surjective.comp (tensorReduction_surj f hf)
  kernel x := by
    change e (tensorReduction x) = 0 ↔ _
    rw [←map_zero e, e.injective.eq_iff]
    exact tensorReduction_kernel f hf x

theorem MarkedSpecialization.ofTensor_apply (e : (S ⊗[R] Γ) ≃ₐ[S] Δ) (x : Γ) :
    (MarkedSpecialization.ofTensor f hf e).red x = e ((1:S) ⊗ₜ[R] x) := rfl

#print axioms tensorReduction_surj
#print axioms tensorReduction_kernel
#print axioms MarkedSpecialization.ofTensor
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Disk GenericDoubleRoot Singular Affine Cech
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {Γ P Q L X : Type u} [Ring Γ] [Algebra (Local.BaseRing c) Γ]
  [Ring P] [Algebra (Local.BaseRing c) P]
  [AddCommGroup Q] [Module (Local.BaseRing c) Q] [AddCommGroup L] [Module (Local.BaseRing c) L]
  [AddCommGroup X] [Module (centralRing K) X] [Algebra (Local.BaseRing c) (centralRing K)]
  (hf : algebraMap (Local.BaseRing c) (centralRing K) = (timeMap c).q)
  (i : Γ →ₐ[Local.BaseRing c] P) (d : P →ₗ[Local.BaseRing c] Q)
  (g : Q →ₗ[Local.BaseRing c] L)
  (v : Option V → Γ) (idem : ∀ j, v j * v j = v j)
  (A : V → Type u) [∀ j, AddCommGroup (A j)] [∀ j, Module (centralRing K) (A j)]
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

include hf idem in
theorem onColumns_of_tensor
    (iso : (centralRing K ⊗[Local.BaseRing c] Γ) ≃ₐ[centralRing K] Module.End (centralRing K) X)
    (j₀ : centralRing K →ₗ[centralRing K] X) (p₀ : X →ₗ[centralRing K] centralRing K)
    (j : ∀ k, A k →ₗ[centralRing K] X) (p : ∀ k, X →ₗ[centralRing K] A k)
    (h₀ : p₀.comp j₀ = LinearMap.id) (h₁ : ∀ k, (p k).comp (j k) = LinearMap.id)
    (mark₀ : iso ((1 : centralRing K) ⊗ₜ[Local.BaseRing c] v none) = j₀.comp p₀)
    (mark₁ : ∀ k, iso ((1 : centralRing K) ⊗ₜ[Local.BaseRing c] v (some k)) = (j k).comp (p k))
    (inj : Function.Injective i) (h : Function.Exact i.toLinearMap d) (e : Function.Exact d g)
    (r₀ : Time.Regular (Local.time c) Q) (r₁ : Time.Regular (Local.time c) L) :
    OnColumns (c:=c) d (fun k => i (v k)) A :=
  onColumns_of_split i d g v idem A (Time.MarkedSpecialization.ofTensor (timeMap c) hf iso)
    j₀ p₀ j p h₀ h₁ mark₀ mark₁ inj h e r₀ r₁

#print axioms onColumns_of_tensor
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
