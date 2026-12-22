import HigherReconstruction.PCCompletedLaws

/-!
# The comparison preserves the actual multiplication on h-words

The ordinary product below is literal multiplication in the universal
quotient algebra, with only a proof of membership in the required piece.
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

def join {n m : ℕ} (x : Weight X n) (y : Weight X m) : Weight X (n+m) :=
  ⟨x.val * y.val,by rw [Nat.add_comm]; exact X.piece_mul x.property y.property⟩

omit [IsAdicComplete I Λ] in
theorem normal_product (n m : ℕ) (x : W n) (y : W m) :
    normal R X hc (n+m) (product R X hc n m x y) =
      join X (normal R X hc n x) (normal R X hc m y) :=
  Subtype.ext (encode_product R X hc n m x y)

theorem wordMap_put (n : ℕ) (x : W n) :
    (wordMap R X hc I).f n (normal R X hc n x) = (view R X I n).put x :=
  (wordMap_normal R X hc I n x).trans (put_eq R X I n x).symm

theorem wordMap_mul (n m : ℕ) (x : Weight X n) (y : Weight X m) :
    (wordMap R X hc I).f (n+m) (join X x y) =
      μ n m ((wordMap R X hc I).f n x) ((wordMap R X hc I).f m y) := by
  obtain ⟨a,rfl⟩ := (normal R X hc n).surjective x
  obtain ⟨b,rfl⟩ := (normal R X hc m).surjective y
  rw [← normal_product,wordMap_put,wordMap_put,wordMap_put,multiply_put]

theorem wordMap_one : (wordMap R X hc I).f 0 ⟨1,by simpa only [map_one] using X.i_mem 1⟩ =
    (1 : Λ) := by
  have h := wordMap_zero R X hc I 1
  have he : (⟨1,by simpa only [map_one] using X.i_mem 1⟩ : Weight X 0) = ⟨X.i 1,X.i_mem 1⟩ :=
    Subtype.ext (map_one X.i).symm
  rw [he]
  exact h

theorem multiply_zero (a b : Λ) : μ 0 0 a b = a * b := by
  have e : product R X hc 0 0 a b = a*b := first_product R X hc 0 a b
  exact (multiply_put R X I hc 0 0 a b).trans (congrArg (view R X I (0+0)).put e)

theorem dg_comparison [IsNoetherianRing R] [Module.Finite R Λ]
    [FiniteDimensional k (R ⧸ I)] [IsAdicComplete I R] (hI : I ≤ Ideal.jacobson ⊥) :
    (∀ n m (x : Weight X n) (y : Weight X m),
      (wordMap R X hc I).f (n+m) (join X x y) =
        μ n m ((wordMap R X hc I).f n x) ((wordMap R X hc I).f m y)) ∧
    (∀ a, (wordMap R X hc I).f 0 ⟨X.i a,X.i_mem a⟩ = a) ∧
    (∀ n, Function.Bijective (cohomMap (wordMap R X hc I) n)) :=
  ⟨wordMap_mul R X I hc,wordMap_zero R X hc I,wordMap_iso R X hc I hI⟩

#print axioms normal_product
#print axioms wordMap_mul
#print axioms wordMap_one
#print axioms multiply_zero
#print axioms dg_comparison
end HigherReconstruction.PCTensor.Words
