import HigherReconstruction.PeifferCountInverse

/-! # Recovering the actual degreewise matrix of a family of classes -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open scoped Classical
universe u v
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {J B : Type} [Fintype J] [Fintype B]

def family (v : J → V) : (J → k) →ₗ[k] V where
  toFun a := ∑ j, a j • v j
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp only [Pi.smul_apply,Finset.smul_sum,smul_eq_mul,mul_smul,RingHom.id_apply]

omit [Fintype B] in
theorem family_matrix (v : J → V) (e : V ≃ₗ[k] (B → k)) :
    LinearMap.toMatrix' (e.toLinearMap.comp (family v)) =
      (fun i j => e (v j) i : Matrix B J k) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change e (∑ j' : J, (if j' = j then (1:k) else 0) • v j') i = e (v j) i
  simp [ite_smul]

theorem family_iff (v : J → V) (e : V ≃ₗ[k] (B → k)) :
    Function.Bijective (family (k := k) v) ↔
    ∃ N, Inverse (fun i j => e (v j) i : Matrix B J k) N := by
  rw [← inverse_iff,← family_matrix,Matrix.toLin'_toMatrix']
  change Function.Bijective (family (k := k) v) ↔ Function.Bijective (e ∘ family v)
  exact (Function.Bijective.of_comp_iff' e.bijective _).symm

#print axioms family_iff

end HigherReconstruction.ContactDescent.Small

