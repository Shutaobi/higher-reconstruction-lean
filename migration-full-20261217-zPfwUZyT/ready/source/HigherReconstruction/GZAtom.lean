import HigherReconstruction.GZCore

/-!
# Generating monomials in the actual algebra on paths avoiding a vertex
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

open Path

def atom (k : Type u) [Field k] (i : I) (s : List J) (p : q.Miss e) : k :=
  if p.val.start=i ∧ p.val.arrows=s then 1 else 0

theorem atom_grade (k : Type u) [Field k] (i : I) (s : List J) (p : q.Miss e)
    (h : -(q.degMiss e p:ℤ) ≠ -(wordDegree q s:ℤ)) : atom q e k i s p = 0 := by
  apply if_neg
  intro he
  change -(wordDegree q p.val.arrows:ℤ) ≠ _ at h
  rw [he.2] at h
  exact h rfl

theorem atom_value (k : Type u) [Field k]
    (i : I) (s : List J) (hc : q.Composable i s) (hn : ¬Hit q e i s) (v : I) (t : List J) :
    coeff q e (atom q e k i s) v t = if v=i ∧ t=s then 1 else 0 := by
  unfold coeff
  split
  · rfl
  · next hh =>
    rw [if_neg]
    rintro ⟨rfl,rfl⟩
    exact hh ⟨hc,hn⟩

theorem atom_cons (k : Type u) [Field k]
    (i : I) (a : J) (s : List J) (hc : q.Composable i (a::s)) (hn : ¬Hit q e i (a::s)) :
    prod q e (atom q e k i [a]) (atom q e k (q.dst a) s) = atom q e k i (a::s) := by
  have hc₁ : q.Composable i [a] := ⟨hc.1,trivial⟩
  have hc₂ : q.Composable (q.dst a) s := hc.2
  obtain ⟨hn₁,hn₂⟩ := miss_cut q e i (a::s) hn [a] s rfl
  have hnt : ¬Hit q e (q.dst a) s := hn₂
  funext p
  unfold prod CompletedPathProduct.mul
  change _ = if p.val.start=i ∧ p.val.arrows=a::s then (1:k) else 0
  cases he : p.val.arrows with
  | nil =>
    rw [sumCuts]
    simp only [ atom_value _ _ _ _ _ hc₁ hn₁]
    simp
  | cons b t =>
    rw [sumCuts,sumCuts_only_first]
    · simp only [ atom_value _ _ _ _ _ hc₁ hn₁,atom_value _ _ _ _ _ hc₂ hnt,finish]
      by_cases h : b=a
      · subst b; by_cases hv : p.val.start=i <;> simp [hv]
      · simp [h]
    · intro l r hl
      simp only [atom_value _ _ _ _ _ hc₁ hn₁]
      simp [hl]

#print axioms atom_value
#print axioms atom_cons
end HigherReconstruction.PCDual.GZ
