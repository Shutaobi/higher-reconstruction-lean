import HigherReconstruction.PeifferExtCyclic

/-!
# Finite columns and semilinear descent across a central specialization
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 22000
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {t : R} {ρ : A →+* B}


variable {V : Type u} [AddCommGroup V] [Module B V] {n : ℕ}

def cols (ρ : A →+* B) (n : ℕ) : (Fin n → A) →ₛₗ[ρ] (Fin n → B) where
  toFun v i := ρ (v i)
  map_add' x y := funext fun i => map_add ρ (x i) (y i)
  map_smul' a x := funext fun i => map_mul ρ a (x i)

def assemble (v : Fin n → M) : (Fin n → A) →ₗ[A] M where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i, (a * x i) • v i) = a • ∑ i, x i • v i
    simp only [Finset.smul_sum,mul_smul]

theorem basis_sum (x : Fin n → A) : (∑ i, x i • (Pi.single i (1 : A) : Fin n → A)) = x := by
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  simp

theorem descend (f : (Fin n → A) →ₛₗ[ρ] V) :
    ∃ g : (Fin n → B) →ₗ[B] V, ∀ x, g (cols ρ n x) = f x := by
  refine ⟨assemble (fun i => f (Pi.single i 1)),fun x => ?_⟩
  have e := congrArg f (basis_sum x)
  rw [map_sum] at e
  simp only [map_smulₛₗ] at e
  exact e

theorem lift_columns (q : M →ₛₗ[ρ] V) (f : (Fin n → A) →ₛₗ[ρ] V)
    (h : ∀ x, ∃ y, q y = f x) :
    ∃ g : (Fin n → A) →ₗ[A] M, ∀ x, q (g x) = f x := by
  choose v hv using fun i : Fin n => h (Pi.single i 1)
  refine ⟨assemble v,fun x => ?_⟩
  change q (∑ i, x i • v i) = f x
  rw [map_sum]
  simp only [map_smulₛₗ,hv]
  have e := congrArg f (basis_sum x)
  rw [map_sum] at e
  simp only [map_smulₛₗ] at e
  exact e

#print axioms cols
#print axioms descend
#print axioms lift_columns

end HigherReconstruction.FiniteQuotient.Central

