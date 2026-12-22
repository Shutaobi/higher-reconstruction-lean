import HigherReconstruction.PeifferSlots
import HigherReconstruction.PeifferConstructParameter

/-! # Finite torsion does not affect H¹: the actual quotient map on fractions -/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


open PowerSeries
namespace Parameter

variable {S : Type u} [Ring S] [Algebra (O k) S] 
  {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) R)


namespace Quotient

variable (q : R →ₐ[O k] S) (onto : Function.Surjective q)
  (ker : ∀ x : R, q x = 0 → ∃ j : ℕ, (X : O k)^j • x = 0)
  {κ : Type u} [Fintype κ] (c : Module.Basis κ (O k) S)

theorem zero_of_killed (i j : ℕ) (a : R) (h : (X : O k)^j • a = 0) :
    slot (k:=k) i a = 0 := by
  rw [Algebra.smul_def,map_pow] at h
  rw [← slot_scale i j a]
  change slot (k:=k) (i+j) ((algebraMap (O k) R X)^j * a) = _
  rw [h,map_zero]

theorem qslot (n : ℕ) (a : R) :
    onPrincipal q.toLinearMap (slot (k:=k) n a) = slot (k:=k) n (q a) :=
  onPrincipal_pure q.toLinearMap (frac 1 n) a

include onto ker c in
theorem bijective : Function.Bijective (onPrincipal q.toLinearMap) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z h
    obtain ⟨i,a,rfl⟩ := slot_rep z
    rw [qslot] at h
    obtain ⟨y,hy⟩ := (slot_kernel c i _).mp h
    obtain ⟨r,rfl⟩ := onto y
    have e : q (a - (parameter k R)^i*r) = 0 := by
      rw [map_sub,map_mul q,map_pow q,parameter,q.commutes,sub_eq_zero]
      exact hy
    obtain ⟨j,hj⟩ := ker _ e
    have w := zero_of_killed i j _ hj
    have hz : slot (k:=k) i ((parameter k R)^i*r) = 0 := by
      simpa [slot_zero] using slot_scale (k:=k) 0 i r
    rwa [map_sub,hz,sub_zero] at w
  · intro z
    obtain ⟨i,a,rfl⟩ := slot_rep z
    obtain ⟨x,rfl⟩ := onto a
    exact ⟨slot (k:=k) i x,qslot q i x⟩

def equiv : Principal k R ≃ₗ[O k] Principal k S :=
  LinearEquiv.ofBijective (onPrincipal q.toLinearMap) (bijective q onto ker c)

theorem formula (i : ℕ) (a : R) :
    equiv q onto ker c (slot (k:=k) i a) = slot (k:=k) i (q a) :=
  qslot q i a

theorem left (a : R) (u : Principal k R) :
    equiv q onto ker c (onPrincipal (k:=k) (LinearMap.mulLeft (O k) a) u) =
    onPrincipal (k:=k) (LinearMap.mulLeft (O k) (q a)) (equiv q onto ker c u) := by
  obtain ⟨n,r,rfl⟩ := slot_rep u
  rw [slot_apply,formula,formula,slot_apply]
  exact congrArg (slot (k:=k) n) (map_mul q a r)

theorem right (a : R) (u : Principal k R) :
    equiv q onto ker c (onPrincipal (k:=k) (LinearMap.mulRight (O k) a) u) =
    onPrincipal (k:=k) (LinearMap.mulRight (O k) (q a)) (equiv q onto ker c u) := by
  obtain ⟨n,r,rfl⟩ := slot_rep u
  rw [slot_apply,formula,formula,slot_apply]
  exact congrArg (slot (k:=k) n) (map_mul q r a)

open Series

def reduction [Algebra k R] [IsScalarTower k (O k) R] [Module.Finite k (R ⧸ atX k R)] (sep : Separated k R) :
    Principal k R ≃ₗ[O k] Principal k (Red k R) :=
  equiv (Ideal.Quotient.mkₐ (O k) (torsion k R)) (Ideal.Quotient.mkₐ_surjective (O k) (torsion k R))
    (fun a h => (qzero a).mp h) (build sep).basis

#print axioms equiv
#print axioms left
#print axioms right
#print axioms reduction
end Quotient
end Parameter
end HigherReconstruction.ResidueDual

