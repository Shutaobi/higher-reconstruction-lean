import HigherReconstruction.PeifferFiniteSeries
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic

/-! # A bounded parameter-torsion submodule is k-finite -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
universe u
variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M]
  [Module (O k) M] [IsScalarTower k (O k) M]



def polynomial (p : O k) (n : ℕ) : O k :=
  ∑ i : Fin n, C (coeff i.val p) * X^i.val

theorem polynomial_spec (p : O k) (n : ℕ) : (X : O k)^n ∣ p - polynomial p n := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub,polynomial,map_sum,Finset.sum_eq_single (⟨j,hj⟩ : Fin n)]
  · rw [coeff_C_mul_X_pow,if_pos rfl,sub_self]
  · intro i _ hi
    exact (coeff_C_mul_X_pow _ _ _).trans (if_neg (fun h => hi (Fin.ext h.symm)))
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem act_truncated (n : ℕ) (ann : ∀ x : M, (X : O k)^n • x = 0) (p : O k) (x : M) :
    p • x = ∑ i : Fin n, coeff i.val p • ((X : O k)^i.val • x) := by
  obtain ⟨q,hq⟩ := polynomial_spec p n
  have e : p • x = polynomial p n • x := by
    rw [← sub_eq_zero,← sub_smul,hq,mul_smul,ann]
  rw [e,polynomial,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul,← PowerSeries.algebraMap_eq,IsScalarTower.algebraMap_smul]

theorem bounded_finite [Module.Finite (O k) M] (n : ℕ) (ann : ∀ x : M, (X : O k)^n • x = 0) :
    Module.Finite k M := by
  obtain ⟨j,f,hf⟩ := Module.Finite.exists_fin' (O k) M
  let b := Pi.basisFun (O k) (Fin j)
  let v (i : Fin j) (l : Fin n) := (X : O k)^l.val • f (b i)
  let g : (Fin j → Fin n → k) →ₗ[k] M := {
    toFun c := ∑ i, ∑ l, c i l • v i l
    map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,
      RingHom.id_apply,Finset.smul_sum] }
  apply Module.Finite.of_surjective g
  intro x
  obtain ⟨a,rfl⟩ := hf x
  refine ⟨fun i l => coeff l.val (b.repr a i),?_⟩
  conv_rhs => rw [← b.sum_repr a]
  rw [map_sum]
  change (∑ i, ∑ l : Fin n, coeff l.val (b.repr a i) • v i l) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact (act_truncated n ann _ _).symm

omit [Module k M] [IsScalarTower k (O k) M] in
theorem uniform [IsNoetherian (O k) M] :
    ∃ n : ℕ, ∀ x : M, (∃ j : ℕ, (X : O k)^j • x = 0) → (X : O k)^n • x = 0 := by
  let f : ℕ →o Submodule (O k) M := {
    toFun j := LinearMap.ker (LinearMap.lsmul (O k) M (X^j))
    monotone' := by
      intro i j h x hx
      change (X : O k)^j • x = 0
      change (X : O k)^i • x = 0 at hx
      rw [← Nat.sub_add_cancel h,pow_add,mul_smul,hx,smul_zero] }
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (O k) M) f
  refine ⟨n,?_⟩
  rintro x ⟨j,hj⟩
  change x ∈ f n
  rw [hn (max n j) (le_max_left _ _)]
  exact f.monotone (le_max_right n j) (show x ∈ f j from hj)

#print axioms bounded_finite
#print axioms uniform
end HigherReconstruction.ResidueDual.Series

