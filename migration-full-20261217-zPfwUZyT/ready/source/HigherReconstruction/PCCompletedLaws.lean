import HigherReconstruction.PCCompletedProduct

/-!
# Unit, associativity and bilinearity on all completed word degrees

Each equality is tested at an arbitrary jet against the same ordinary
lifts on the two sides. This uses no common lift valid at every jet.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

variable (I : Ideal R) [IsAdicComplete I Λ]
local notation "F" => Finished R X I

variable (hc : Function.Bijective (scalar R X))
local notation "μ" => multiply R X I hc
local notation "D₁" => completedD R X I
local notation "J" => lift_multiply R X I hc

theorem multiply_add_left (n m : ℕ) (u v : F n) (w : F m) :
    μ n m (u+v) w = μ n m u w + μ n m v w := by
  apply test R X I
  intro j
  obtain ⟨x,hx⟩ := lift R X I j u
  obtain ⟨y,hy⟩ := lift R X I j v
  obtain ⟨z,hz⟩ := lift R X I j w
  refine ⟨_,J (lift_add R X I hx hy) hz,?_⟩
  rw [add_product]
  exact lift_add R X I (J hx hz) (J hy hz)

theorem multiply_add_right (n m : ℕ) (u : F n) (v w : F m) :
    μ n m u (v+w) = μ n m u v + μ n m u w := by
  apply test R X I
  intro j
  obtain ⟨x,hx⟩ := lift R X I j u
  obtain ⟨y,hy⟩ := lift R X I j v
  obtain ⟨z,hz⟩ := lift R X I j w
  refine ⟨_,J hx (lift_add R X I hy hz),?_⟩
  rw [map_add]
  exact lift_add R X I (J hx hy) (J hx hz)

theorem multiply_smul_left (n m : ℕ) (c : k) (u : F n) (v : F m) :
    μ n m (c • u) v = c • μ n m u v := by
  apply test R X I
  intro j
  obtain ⟨x,hx⟩ := lift R X I j u
  obtain ⟨y,hy⟩ := lift R X I j v
  refine ⟨_,J (lift_smul R X I c hx) hy,?_⟩
  rw [smul_product]
  exact lift_smul R X I c (J hx hy)

theorem multiply_smul_right (n m : ℕ) (c : k) (u : F n) (v : F m) :
    μ n m u (c • v) = c • μ n m u v := by
  apply test R X I
  intro j
  obtain ⟨x,hx⟩ := lift R X I j u
  obtain ⟨y,hy⟩ := lift R X I j v
  refine ⟨_,J hx (lift_smul R X I c hy),?_⟩
  rw [map_smul]
  exact lift_smul R X I c (J hx hy)

def bilinear (n m : ℕ) : F n →ₗ[k] F m →ₗ[k] F (n+m) :=
  LinearMap.mk₂ k (μ n m) (multiply_add_left R X I hc n m) (multiply_smul_left R X I hc n m)
    (multiply_add_right R X I hc n m) (multiply_smul_right R X I hc n m)

theorem multiply_assoc (n m p : ℕ) (u : F n) (v : F m) (w : F p) :
    μ (n+m) p (μ n m u v) w =
      reindex F (Nat.add_assoc n m p).symm (μ n (m+p) u (μ m p v w)) := by
  apply test R X I
  intro j
  obtain ⟨x,hx⟩ := lift R X I j u
  obtain ⟨y,hy⟩ := lift R X I j v
  obtain ⟨z,hz⟩ := lift R X I j w
  refine ⟨_,J (J hx hy) hz,?_⟩
  rw [product_assoc]
  exact lift_reindex R X I _ (J hx (J hy hz))

theorem one_multiply (n : ℕ) (u : F n) :
    reindex F (Nat.zero_add n) (μ 0 n (1 : Λ) u) = u := by
  apply test R X I
  intro j
  obtain ⟨x,hx⟩ := lift R X I j u
  refine ⟨_,lift_reindex R X I (Nat.zero_add n) (J (lift_zero R X I j 1) hx),?_⟩
  rw [one_product]
  exact hx

theorem multiply_one (n : ℕ) (u : F n) :
    μ n 0 u (1 : Λ) = u := by
  apply test R X I (n:=n)
  intro j
  obtain ⟨x,hx⟩ := lift R X I j u
  refine ⟨_,J hx (lift_zero R X I j 1),?_⟩
  exact (product_one R X hc n x).symm ▸ hx

#print axioms bilinear
#print axioms multiply_assoc
#print axioms one_multiply
#print axioms multiply_one
end HigherReconstruction.PCTensor.Words
