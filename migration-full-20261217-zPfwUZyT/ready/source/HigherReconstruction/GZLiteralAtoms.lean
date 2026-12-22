import HigherReconstruction.GZLiteralPresentation
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (sumCuts sumCuts_only_first wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def atom (i : I) (s : List J) : q.Path → k :=
  fun p => if p.start=i ∧ p.arrows=s then 1 else 0

theorem atom_grade (i : I) (s : List J) :
    homogeneous (-(wordDegree q s : ℤ)) (atom (k:=k) (q:=q) i s) := by
  intro p h
  apply if_neg
  rintro ⟨_,hp⟩
  apply h
  rw [degree,hp]

theorem atom_full (i : I) (s : List J) (hc : q.Composable i s) (v : I) (t : List J) :
    full q (atom (k:=k) i s) v t = if v=i ∧ t=s then 1 else 0 := by
  unfold full
  split
  · rfl
  · next hh =>
    rw [if_neg]
    rintro ⟨rfl,rfl⟩
    exact hh hc

theorem atom_cons (i : I) (a : J) (s : List J) (hc : q.Composable i (a::s)) :
    prod (atom (k:=k) i [a]) (atom (q.dst a) s) = atom (q:=q) i (a::s) := by
  have hc₁ : q.Composable i [a] := ⟨hc.1,trivial⟩
  have hc₂ : q.Composable (q.dst a) s := hc.2
  funext p
  unfold prod CompletedPathProduct.mul
  change _ = if p.start=i ∧ p.arrows=a::s then (1:k) else 0
  cases he : p.arrows with
  | nil =>
    rw [sumCuts]
    simp only [atom_full _ _ hc₁]
    simp
  | cons b t =>
    rw [sumCuts,sumCuts_only_first]
    · simp only [atom_full _ _ hc₁,atom_full _ _ hc₂,finish]
      by_cases h : b=a
      · subst b; by_cases hv : p.start=i <;> simp [hv]
      · simp [h]
    · intro l r hl
      simp only [atom_full _ _ hc₁]
      simp [hl]

theorem atom_path (p : q.Path) :
    atom (k:=k) (q:=q) p.start p.arrows = (Pi.single p 1 : q.Path → k) := by
  funext z
  by_cases H : z = p
  · subst z; simp [atom]
  · have n : ¬ (z.start=p.start ∧ z.arrows=p.arrows) := by
      rintro ⟨hx,hy⟩
      apply H
      cases z
      cases p
      simp only at hx hy
      subst_vars
      rfl
    simp [atom,n,H]

#print axioms atom_cons
#print axioms atom_path
end HigherReconstruction.PCDual.GZ.Literal

