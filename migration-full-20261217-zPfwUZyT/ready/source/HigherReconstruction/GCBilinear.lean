import HigherReconstruction.GCApprox

/-!
# Bilinearity for the derivative with a marked insertion
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

variable (i : J) (x y z : Free k J)

theorem depth_add₁ (n : ℕ) :
    partialD i n (x+y) z = partialD i n x z + partialD i n y z := by
  induction n generalizing x y z with
  | zero => simp only [partialD,add_zero]
  | succ n ih =>
    simp only [partialD,tail_add,add_mul,ih,Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

theorem depth_add₂ (n : ℕ) :
    partialD i n z (x+y) = partialD i n z x + partialD i n z y := by
  induction n generalizing x y z with
  | zero => simp only [partialD,add_zero]
  | succ n ih =>
    simp only [partialD,mul_add,add_mul,ih,Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

theorem depth_smul₁ (r : k) (n : ℕ) :
    partialD i n (r • x) z = r • partialD i n x z := by
  induction n generalizing x z with
  | zero => simp only [partialD,smul_zero]
  | succ n ih =>
    simp only [partialD,tail_smul,smul_mul_assoc,ih,smul_add,Finset.smul_sum]

theorem depth_smul₂ (r : k) (n : ℕ) :
    partialD i n z (r • x) = r • partialD i n z x := by
  induction n generalizing x z with
  | zero => simp only [partialD,smul_zero]
  | succ n ih =>
    simp only [partialD,mul_smul_comm,smul_mul_assoc,ih,smul_add,Finset.smul_sum]

def marked (k : Type u) [Field k] (i : J) : Free k J →ₗ[k] Free k J →ₗ[k] Free k J :=
  LinearMap.mk₂ k (D i)
    (by intro x y z;apply free_ext;intro w
        simp only [D,diag,map_add,fromList_eval,depth_add₁])
    (by intro r x z;apply free_ext;intro w
        simp only [D,diag,map_smul,fromList_eval,depth_smul₁])
    (by intro z x y;apply free_ext;intro w
        simp only [D,diag,map_add,fromList_eval,depth_add₂])
    (by intro r z x;apply free_ext;intro w
        simp only [D,diag,map_smul,fromList_eval,depth_smul₂])

theorem D_add₁ : D i (x+y) z = D i x z + D i y z :=
  DFunLike.congr_fun (map_add (marked k i) x y) z

theorem D_add₂ : D i z (x+y) = D i z x + D i z y := map_add (marked k i z) x y

theorem D_smul₁ (r : k) : D i (r • x) z = r • D i x z :=
  DFunLike.congr_fun (map_smul (marked k i) r x) z

theorem D_smul₂ (r : k) : D i z (r • x) = r • D i z x := map_smul (marked k i z) r x

theorem D_sub₁ : D i (x-y) z = D i x z - D i y z :=
  DFunLike.congr_fun (map_sub (marked k i) x y) z

theorem D_sub₂ : D i z (x-y) = D i z x - D i z y := map_sub (marked k i z) x y

theorem D_sum₂ {A : Type u} [Fintype A] (f : A → Free k J) :
    D i z (∑ a, f a) = ∑ a, D i z (f a) := map_sum (marked k i z) _ _

#print axioms marked
#print axioms D_add₁
#print axioms D_sum₂
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
