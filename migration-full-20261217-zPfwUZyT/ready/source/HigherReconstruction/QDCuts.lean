import HigherReconstruction.CompletedPathProduct
import HigherReconstruction.PDMultiplicative

/-!
# First visits locate one and only one cut of a composable path

Empty initial and terminal paths are included. No assumption forbids
returns to the deleted vertex, loops there, or an initially deleted vertex.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)


def First (v : I) (s : List J) : Prop :=
  finish q v s = e ∧ ∀ l r, l ++ r = s → r ≠ [] → finish q v l ≠ e

def Hit (v : I) (s : List J) : Prop := v=e ∨ ∃ a∈s, q.dst a = e

theorem hit_nil (v : I) : Hit q e v [] ↔ v=e := by simp [Hit]

theorem hit_cons (v : I) (a : J) (s : List J) :
    Hit q e v (a::s) ↔ v=e ∨ Hit q e (q.dst a) s := by
  simp [Hit]

theorem first_nil (v : I) : First q e v [] ↔ v=e := by
  simp [First,finish]

theorem first_cons (v : I) (a : J) (s : List J) :
    First q e v (a::s) ↔ v≠e ∧ First q e (q.dst a) s := by
  constructor
  · rintro ⟨he,h⟩
    exact ⟨h [] (a::s) rfl (by simp),he,fun l r hl hr =>
      h (a::l) r (by simp [hl]) hr⟩
  · rintro ⟨hv,he,h⟩
    refine ⟨he,?_⟩
    rintro (_|⟨b,l⟩) r hbr hr
    · exact hv
    · obtain ⟨rfl,hl⟩ := List.cons.inj hbr
      exact h l r hl hr

theorem hit_finish (v : I) (s : List J) (h : finish q v s = e) : Hit q e v s := by
  induction s generalizing v with
  | nil => exact Or.inl h
  | cons a s ih => exact (hit_cons _ _ _ _ _).mpr (Or.inr (ih _ h))

theorem no_end (v : I) (s : List J) (h : ¬Hit q e v s) :
    ∀ l r, l ++ r = s → finish q v l ≠ e := by
  rintro l r rfl hf
  apply h
  rcases hit_finish q e v l hf with hv|⟨a,ha,hb⟩
  · exact Or.inl hv
  · exact Or.inr ⟨a,List.mem_append.mpr (Or.inl ha),hb⟩

theorem first_count (v : I) (s : List J) (z : X) :
    sumCuts (fun l _ => if First q e v l then z else 0) s =
      if Hit q e v s then z else 0 := by
  induction s generalizing v with
  | nil => simp [sumCuts,first_nil,hit_nil]
  | cons a s ih =>
    by_cases hv : v=e
    · simp only [sumCuts,first_nil,first_cons,hit_cons,hv,ne_eq,not_true_eq_false,
        false_and,if_false,if_true,true_or]
      rw [sumCuts_zero,add_zero]
    · simp only [sumCuts,first_nil,first_cons,hit_cons,hv,ne_eq,not_false_eq_true,
        true_and,if_false,false_or,zero_add]
      exact ih _

theorem skip (v : I) (s t : List J) (h : First q e v s) (f : List J → List J → X)
    (hz : ∀ l r, finish q v l ≠ e → f l r = 0) :
    sumCuts f (s++t) = sumCuts (fun l r => f (s++l) r) t := by
  induction s generalizing f v with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨hv,ha⟩ := (first_cons _ _ _ _ _).mp h
    rw [List.cons_append,sumCuts,hz [] _ hv,zero_add]
    exact ih (q.dst a) ha (fun l r => f (a::l) r) (fun l r h => hz _ _ h)

theorem map_cuts (f : V →ₗ[k] W) (g : List J → List J → V) (s : List J) :
    f (sumCuts g s) = sumCuts (fun l r => f (g l r)) s := by
  induction s generalizing g with
  | nil => rfl
  | cons a s ih => rw [sumCuts,map_add,ih,sumCuts]

#print axioms first_count
#print axioms skip
end HigherReconstruction.PCDual.Path

