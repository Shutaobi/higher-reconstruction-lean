import HigherReconstruction.PDProduct
import HigherReconstruction.PDGradedPair
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Multiplication on completed h-words

Every output weight is the finite antidiagonal sum of concatenations
of input weights. Nothing requires a bound on input support; grading
and preservation hold on the actual completed product.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

namespace Pieces
variable {P Q : Pieces k}

namespace Products
variable (p : Products P)

def put (i : ℕ) : P.At i →ₗ[k] P.Total := LinearMap.single k P.At i

theorem put_apply (i : ℕ) (x : P.At i) : put i x i = x := by
  change (Pi.single i x : P.Total) i = _
  rw [Pi.single_eq_same]

theorem put_other (i j : ℕ) (h : i ≠ j) (x : P.At i) : put i x j = 0 := by
  change (Pi.single i x : P.Total) j = _
  rw [Pi.single_eq_of_ne (Ne.symm h)]

def prod (x y : P.Total) : P.Total :=
  fun n => ∑ u ∈ Finset.antidiagonal n,
    put (u.1+u.2) (p.mul u.1 u.2 (x u.1) (y u.2)) n

theorem prod_add_left (x y z : P.Total) :
    p.prod (x+y) z = p.prod x z + p.prod y z := by
  funext n
  simp only [prod,mul,Pi.add_apply,Arrow.mul_add_left,map_add,Finset.sum_add_distrib]

theorem prod_add_right (x y z : P.Total) :
    p.prod x (y+z) = p.prod x y + p.prod x z := by
  funext n
  simp only [prod,mul,Pi.add_apply,Arrow.mul_add_right,map_add,Finset.sum_add_distrib]

theorem prod_smul_left (r : k) (x y : P.Total) : p.prod (r•x) y = r • p.prod x y := by
  funext n
  simp only [prod,mul,Pi.smul_apply,Arrow.mul_smul_left,map_smul,Finset.smul_sum]

theorem prod_smul_right (r : k) (x y : P.Total) : p.prod x (r•y) = r • p.prod x y := by
  funext n
  simp only [prod,mul,Pi.smul_apply,Arrow.mul_smul_right,map_smul,Finset.smul_sum]

def product : P.Total →ₗ[k] P.Total →ₗ[k] P.Total :=
  LinearMap.mk₂ k p.prod p.prod_add_left p.prod_smul_left p.prod_add_right p.prod_smul_right

theorem prod_grade {i j : ℤ} {x y : P.Total} (hx : x ∈ P.grade i) (hy : y ∈ P.grade j) :
    p.prod x y ∈ P.grade (i+j) := by
  intro n
  apply Submodule.sum_mem
  intro u _
  exact single_grade (P:=P) (u.1+u.2)
    ((p.split u.1 u.2).mul_grade (hx u.1) (hy u.2)) n

theorem prod_single (i j : ℕ) (x : P.At i) (y : P.At j) :
    p.prod (put i x) (put j y) = put (i+j) (p.mul i j x y) := by
  funext n
  rw [prod,Finset.sum_eq_single (i,j)]
  · simp only [put_apply]
  · rintro ⟨a,b⟩ _ hne
    change put (a+b) (p.mul a b (put i x a) (put j y b)) n = 0
    have hz : p.mul a b (put i x a) (put j y b) = 0 := by
      change (p.split a b).bilinear _ _ = 0
      by_cases ha : i = a
      · have hb : j ≠ b := fun h => hne (Prod.ext ha.symm h.symm)
        rw [put_other j b hb,map_zero]
      · rw [put_other i a ha,map_zero,LinearMap.zero_apply]
    rw [hz,map_zero];rfl
  · intro hnot
    have he : i+j≠n := fun h => hnot (Finset.mem_antidiagonal.mpr h)
    exact put_other _ _ he _

theorem Preserves.product {p : Products P} {q : Products Q} {f : Map P Q}
    (h : p.Preserves q f) (x y : Q.Total) :
    f.apply (q.prod x y) = p.prod (f.apply x) (f.apply y) := by
  funext n
  rw [Map.apply_word,prod,prod,map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hu
  have he : a+b=n := Finset.mem_antidiagonal.mp hu
  subst n
  simp only [put_apply,h.mul,Map.apply_word]

#print axioms product
#print axioms Preserves.product
#print axioms prod_grade
#print axioms prod_single
end Products
end Pieces
end HigherReconstruction.PCDual

