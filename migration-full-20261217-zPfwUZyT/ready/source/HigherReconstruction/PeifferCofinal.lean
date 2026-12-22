import HigherReconstruction.PeifferParameter

/-! # Cofinality without any parameter compatibility

An arbitrary k-algebra isomorphism between the two reduced algebras
takes a chosen parameter to a divisor of a power of the other parameter.
Use only the finite basis on the source: a nonzero series in the target
parameter vanishes on reduction modulo the source parameter, and every
nonzero series divides a power of X.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


open PowerSeries
namespace Parameter

variable {S : Type u} [Ring S] [Algebra (O k) S] 
  [Algebra k R] [IsScalarTower k (O k) R] [Algebra k S] [IsScalarTower k (O k) S]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) R)



theorem unit_of_constant [IsLocalRing (O k)] (p : O k) (h : coeff 0 p ≠ 0) : IsUnit p := by
  rw [IsLocalRing.notMem_maximalIdeal.symm,
    ← IsLocalRing.ker_eq_maximalIdeal (constantCoeff (R:=k)) constantCoeff_surj]
  change constantCoeff p ≠ 0
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact h

theorem divides_power [IsLocalRing (O k)] (p : O k) (ne : p ≠ 0) :
    ∃ n : ℕ, p ∣ (X : O k) ^ n := by
  classical
  have ex : ∃ n : ℕ, coeff n p ≠ 0 := by
    by_contra! h
    exact ne (PowerSeries.ext (fun n => by rw [h n,map_zero]))
  let n := Nat.find ex
  have h : X ^ n ∣ p := X_pow_dvd_iff.mpr (fun i hi => not_not.mp (Nat.find_min ex hi))
  obtain ⟨u,hu⟩ := h
  have nc : coeff 0 u ≠ 0 := by
    rw [← coeff_mul_X_pow u n 0,zero_add,mul_comm u,← hu]
    exact Nat.find_spec ex
  obtain ⟨v,hv⟩ := (unit_of_constant u nc).exists_right_inv
  exact ⟨n,v,by rw [hu,mul_assoc,hv,mul_one]⟩

def reduced : R →ₗ[k] (ι → k) :=
  LinearMap.pi (fun i => (coeff 0).comp ((b.coord i).restrictScalars k))

theorem reduction_zero (x : R) (h : reduced b x = 0) :
    ∃ y : R, x = algebraMap (O k) R X * y := by
  classical
  have each (i : ι) : (X : O k) ∣ b.equivFun x i := by
    apply X_dvd_iff.mpr
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact congrFun h i
  choose f hf using each
  refine ⟨b.equivFun.symm f, ?_⟩
  rw [← Algebra.smul_def]
  apply b.equivFun.injective
  rw [map_smul,b.equivFun.apply_symm_apply]
  exact funext hf

theorem nonzero_ker (g : O k →ₗ[k] (ι → k)) : ∃ p, p ≠ 0 ∧ g p = 0 := by
  by_contra! h
  have hinj : Function.Injective g := by
    intro x y e
    by_contra ne
    exact h (x-y) (sub_ne_zero.mpr ne) (by rw [map_sub,e,sub_self])
  exact infinite k (Module.Finite.of_injective g hinj)

include b in
theorem cofinal [IsLocalRing (O k)] (φ : R ≃ₐ[k] S) :
    ∃ n : ℕ, ∃ z : S, (algebraMap (O k) S X)^n = φ (algebraMap (O k) R X) * z := by
  let t : O k →ₗ[k] S := (Algebra.linearMap (O k) S).restrictScalars k
  obtain ⟨p,np,hp⟩ := nonzero_ker ((reduced b).comp (φ.symm.toLinearMap.comp t))
  obtain ⟨x,hx⟩ := reduction_zero b (φ.symm (algebraMap (O k) S p)) hp
  obtain ⟨n,v,hv⟩ := divides_power p np
  have e := congrArg φ hx
  rw [φ.apply_symm_apply,map_mul] at e
  exact ⟨n,φ x * algebraMap (O k) S v,by rw [← map_pow,hv,map_mul,e,mul_assoc]⟩

#print axioms divides_power
#print axioms cofinal
end Parameter
end HigherReconstruction.ResidueDual

