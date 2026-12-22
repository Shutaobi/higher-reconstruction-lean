import HigherReconstruction.PCCompletedProduct

/-!
# The completed differential satisfies the graded Leibniz rule

The two edge identities (one weight zero) and the positive-positive
identity together handle every product, with the Koszul sign arising
from the left word degree.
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
def stepD (n : ℕ) : F (n+1) →ₗ[k] F n := completedD R X I n
local notation "D₁" => stepD R X I
local notation "J" => lift_multiply R X I hc


theorem step_lift {j n : ℕ} {u : F (n+1)} {x : W (n+1)} (hx : Matches R X I j u x) :
    Matches R X I j (D₁ n u) (ordinaryD R X n x) := lift_d R X I hx

def sample (j n : ℕ) (u : F n) : W n :=
  (view R X I n).choose j ((view R X I n).out j u)

theorem sample_lift (j n : ℕ) (u : F n) : Matches R X I j u (sample R X I j n u) :=
  ((view R X I n).choose_spec j _).symm

theorem aligned {j n : ℕ} {u v : F n} {x y : W n}
    (hu : Matches R X I j u x) (hv : Matches R X I j v y) (he : x = y) :
    ∃ z, Matches R X I j u z ∧ Matches R X I j v z :=
  ⟨x,hu,he.symm ▸ hv⟩

theorem d_multiply_zero (n : ℕ) (u : F (n+1)) (a : Λ) :
    D₁ n (μ (n+1) 0 u a) = μ n 0 (D₁ n u) a := by
  apply test R X I (n:=n)
  intro j
  have hx := sample_lift R X I j (n+1) u
  have ha := lift_zero R X I j a
  exact aligned R X I (step_lift R X I (n:=n) (J hx ha)) (J (step_lift R X I hx) ha)
    (d_product_zero R X hc n _ a)

theorem d_zero_multiply (m : ℕ) (a : Λ) (v : F (m+1)) :
    D₁ m (reindex F (Nat.zero_add (m+1)) (μ 0 (m+1) a v)) =
      reindex F (Nat.zero_add m) (μ 0 m a (D₁ m v)) := by
  apply test R X I (n:=m)
  intro j
  have hy := sample_lift R X I j (m+1) v
  have ha := lift_zero R X I j a
  exact aligned R X I (step_lift R X I (lift_reindex R X I (Nat.zero_add (m+1)) (J ha hy)))
    (lift_reindex R X I (Nat.zero_add m) (J ha (step_lift R X I hy)))
    (d_zero_product R X hc m a _)

theorem d_multiply (n m : ℕ) (u : F (n+1)) (v : F (m+1)) :
    D₁ (n+(m+1)) (reindex F (product_index n m) (μ (n+1) (m+1) u v)) =
      μ n (m+1) (D₁ n u) v +
      sign k (n+1) • reindex F (succ_index n m) (μ (n+1) m u (D₁ m v)) := by
  apply test R X I (n:=n+(m+1))
  intro j
  have hx := sample_lift R X I j (n+1) u
  have hy := sample_lift R X I j (m+1) v
  exact aligned R X I
    (step_lift R X I (lift_reindex R X I (product_index n m) (J hx hy)))
    (lift_add R X I (J (step_lift R X I hx) hy)
      (lift_smul R X I (sign k (n+1))
        (lift_reindex R X I (succ_index n m) (J hx (step_lift R X I hy)))))
    (d_product R X hc n m _ _)

#print axioms d_multiply_zero
#print axioms d_zero_multiply
#print axioms d_multiply
end HigherReconstruction.PCTensor.Words
