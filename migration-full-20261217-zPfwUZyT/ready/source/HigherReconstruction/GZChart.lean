import HigherReconstruction.GZBasis
import HigherReconstruction.GZSource

/-!
# Recover the §6.3 test model from the original completed path algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

open HigherReconstruction.PCTensor

variable {V : Type u} [AddCommGroup V] [Module k V] {A : Discrete k V}

/-- Zero extension to noncomposable words. -/
def full (f : q.Path → k) (v : I) (s : List J) : k :=
  if h : q.Composable v s then f ⟨v,s,h⟩ else 0

structure PathChart (T : AlgebraData A) extends Chart k V q.Path where
  degree : ∀ n x, x ∈ A.pc.C n → ∀ p, -(wordDegree q p.arrows:ℤ) ≠ n → values x p = 0
  vertex : ∀ p, values T.e p = if p.start=e ∧ p.arrows=[] then 1 else 0
  product : ∀ x y p, values (T.μ.f (pairing x y)) p =
      CompletedPathProduct.mul q (full q (values x)) (full q (values y)) p.start p.arrows

namespace PathChart
variable {q e} {T : AlgebraData A} (C : PathChart q e T)

theorem finite_sum (A : Discrete k V) (x : V) :
    ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → x = ∑ j ∈ t, A.proj j x := by
  refine A.generate (fun z => ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t →
    z = ∑ j ∈ t, A.proj j z) ?_ ?_ ?_ x
  · exact ⟨∅, fun t _ => by simp⟩
  · rintro u v ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t,fun w hw => ?_⟩
    simp only [map_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hs w (Finset.subset_union_left.trans hw))
      (ht w (Finset.subset_union_right.trans hw))
  · intro i z hz
    refine ⟨{i},fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem i (ht (Finset.mem_singleton_self _))]
    · rw [A.proj_same hz]
    · exact fun j _ hj => A.proj_ne hz (Ne.symm hj)

theorem basis_grade (p : q.Path) :
    C.basis p ∈ A.C (-(wordDegree q p.arrows:ℤ)) := by
  obtain ⟨s,hs⟩ := finite_sum A (C.basis p)
  rw [hs s (Finset.Subset.refl _)]
  apply Submodule.sum_mem
  intro n _
  by_cases h : -(wordDegree q p.arrows:ℤ) = n
  · subst n;exact A.image _ _
  · have he : A.proj n (C.basis p) = 0 := by
      apply separated (k:=k)
      intro l
      rw [map_zero]
      exact (C.value (transpose (A.proj n) l) p).trans
        (C.degree n _ (A.restrict_mem n l) p h)
    rw [he];exact (A.C _).zero_mem

theorem values_at (x : Dual k V) (v : I) (s : List J) :
    x (Path.atPath q C.basis v s) = full q (C.values x) v s := by
  unfold Path.atPath full
  split
  · exact C.value _ _
  · exact map_zero _

def model : Path.Model q e T.pointed :=
  Path.fromProduct q e T C.basis C.basis_grade
    (fun p => (C.value T.e p).trans (C.vertex p))
    (by
      intro x y p
      rw [C.value,C.product]
      simp only [C.values_at])

theorem eval (x : Dual k V) (p : q.Path) : x (C.model.b p) = C.values x p :=
  C.value x p

def single (i : I) (s : List J) : Dual k V :=
  C.values.symm (fun p => if p.start=i ∧ p.arrows=s then 1 else 0)

theorem single_eq (i : I) (s : List J) :
    C.single i s = generator C.model i s := by
  apply C.model.b.ext
  intro p
  rw [C.eval,generator_apply,single,LinearEquiv.apply_symm_apply]

#print axioms basis_grade
#print axioms model
#print axioms single_eq
end PathChart
end HigherReconstruction.PCDual.GZ
