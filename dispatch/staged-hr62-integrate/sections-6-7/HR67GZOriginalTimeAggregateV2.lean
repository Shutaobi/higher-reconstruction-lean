import HigherReconstruction.HR67GZOriginalTimeVertexGate
import HigherReconstruction.GZSandwichBoundaryWord
import HigherReconstruction.GZJetPathIdeal

/-! The original per-vertex time row follows from VdB's one equation
for the sum of all original time loops. No local time row is assumed. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def originalUncutMomentTerm (a : J) : (gamma q).Path → k :=
  prod (atom (q:=gamma q) (q.src a) [original a]) (atom (q.dst a) [reverse a]) -
    prod (atom (q:=gamma q) (q.dst a) [reverse a]) (atom (q.src a) [original a])

def originalUncutMoment (s : Finset J) : (gamma q).Path → k :=
  ∑ a ∈ s, originalUncutMomentTerm (k:=k) q a

private theorem originalUncutMomentTerm_at_vertex (i : I) (a : J) (p : (gamma q).Path)
    (hi : p.start = i) :
    originalUncutMomentTerm (k:=k) q a p = originalTimeTerm (k:=k) q i a p := by
  have hf : prod (atom (k:=k) (q:=gamma q) (q.src a) [original a])
      (atom (q.dst a) [reverse a]) = atom (q.src a) [original a, reverse a] :=
    atom_cons (q:=gamma q) (q.src a) (original a) [reverse a] ⟨rfl, rfl, trivial⟩
  have hg : prod (atom (k:=k) (q:=gamma q) (q.dst a) [reverse a])
      (atom (q.src a) [original a]) = atom (q.dst a) [reverse a, original a] :=
    atom_cons (q:=gamma q) (q.dst a) (reverse a) [original a] ⟨rfl, rfl, trivial⟩
  rw [originalUncutMomentTerm, hf, hg, originalTimeTerm]
  change atom (k:=k) (q:=gamma q) (q.src a) [original a, reverse a] p -
      atom (k:=k) (q:=gamma q) (q.dst a) [reverse a, original a] p =
    (if q.src a = i then atom (k:=k) (q:=gamma q) i [original a, reverse a] else 0) p -
      (if q.dst a = i then atom (k:=k) (q:=gamma q) i [reverse a, original a] else 0) p
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases h : q.src a = i
    · rw [if_pos h, h]
    · have hn : p.start ≠ q.src a := fun he => h (he.symm.trans hi)
      simp [h, atom, hn]
  · by_cases h : q.dst a = i
    · rw [if_pos h, h]
    · have hn : p.start ≠ q.dst a := fun he => h (he.symm.trans hi)
      simp [h, atom, hn]

theorem originalUncutMoment_project (s : Finset J) (i : I) :
    prod (atom (q:=gamma q) i []) (originalUncutMoment (k:=k) q s) = bracket q k s i := by
  funext p
  rw [originalCoefficientVertex_left, originalTime_bracket_as_words, Finset.sum_apply]
  by_cases hi : p.start = i
  · rw [if_pos hi, originalUncutMoment, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun a _ => originalUncutMomentTerm_at_vertex q i a p hi)
  · rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [originalTimeTerm_support_value]
    simp [hi]

def originalTotalTimeCoefficients [Fintype I] : (gamma q).Path → k :=
  ∑ j : I, atom (q:=gamma q) j [time j]

theorem originalTotalTimeCoefficients_project [Fintype I] (i : I) :
    prod (atom (q:=gamma q) i []) (originalTotalTimeCoefficients (k:=k) q) =
      atom (q:=gamma q) i [time i] := by
  funext p
  rw [originalCoefficientVertex_left]
  by_cases hi : p.start = i
  · rw [if_pos hi, originalTotalTimeCoefficients, Finset.sum_apply]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    have h : p.start ≠ j := fun he => hj (he.symm.trans hi)
    simp [atom, h]
  · rw [if_neg hi]
    simp [atom, hi]

/-- The two existing names for the very same uncut word select the same coefficients. -/
theorem originalGammaSingle_eq_atom (i : I) (w : List (Letter I J)) :
    single (k:=k) (q:=q) i w = atom (k:=k) (q:=gamma q) i w := by
  funext p
  by_cases h : p.start = i ∧ p.arrows = w
  · simp [single, atom, h]
  · simp [single, atom, h]

theorem originalTime_from_total_moment [Fintype I] [Fintype J]
    (E : CoefficientDifferential (k:=k) (gamma q))
    (h : E.d (originalTotalTimeCoefficients (k:=k) q) =
      originalUncutMoment (k:=k) q Finset.univ) (i : I) :
    E.d (single (q:=q) i [time i]) = bracket q k Finset.univ i := by
  have hv : E.d (atom (k:=k) (q:=gamma q) i []) = 0 := generator_zero E i [] rfl
  have hs : signed (atom (k:=k) (q:=gamma q) i []) = atom i [] :=
    signed_zero (atom_grade (k:=k) (q:=gamma q) i [])
  rw [originalGammaSingle_eq_atom q i [time i]]
  rw [← originalTotalTimeCoefficients_project q i, E.leibniz, hv, hs, h,
    prod_zero_left, zero_add]
  exact originalUncutMoment_project q Finset.univ i

#print axioms originalUncutMoment_project
#print axioms originalTotalTimeCoefficients_project
#print axioms originalTime_from_total_moment
end HigherReconstruction.PCDual.GZ.Literal
end
