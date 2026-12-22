import HigherReconstruction.GRGraph

/-!
# Reindexing the Ginzburg alphabet with every reverse arrow and time loop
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

variable {I' J' : Type u} (r : GradedQuiver I' J')
namespace Relabel
variable {q e r} (L : Relabel q e r)

def paired := Sum.map L.a L.a
def letter := Sum.map L.paired L.v

theorem paired_injective : Function.Injective L.paired := L.ainj.sumMap L.ainj
theorem letter_injective : Function.Injective L.letter := L.paired_injective.sumMap L.vinj

theorem letter_orig (x : J') : L.letter (original x) = original (L.a x) := rfl
theorem letter_reverse (x : J') : L.letter (reverse x) = reverse (L.a x) := rfl
theorem letter_time (i : I') : L.letter (time i) = time (L.v i) := rfl

theorem letter_range (b : Letter I J) :
    survives (gamma q) e b ↔ ∃ x, L.letter x = b := by
  constructor
  · intro hb
    rcases b with (a|a)|i
    · obtain ⟨x,hx⟩ := (L.arange a).mp hb
      exact ⟨original x,congrArg original hx⟩
    · obtain ⟨x,hx⟩ := (L.arange a).mp ((survives_reverse q e a).mp hb)
      exact ⟨reverse x,congrArg reverse hx⟩
    · obtain ⟨i',hi'⟩ := (L.vrange i).mp ((survives_time q e i).mp hb)
      exact ⟨time i',congrArg time hi'⟩
  · rintro ⟨(x|x)|i,rfl⟩
    · exact L.arrow x
    · exact (survives_reverse q e _).mpr (L.arrow x)
    · exact (survives_time q e _).mpr (L.vertex i)

def graded : Relabel (gamma q) e (gamma r) where
  v := L.v
  a := L.letter
  vinj := L.vinj
  ainj := L.letter_injective
  vrange := L.vrange
  arange := L.letter_range
  src := by
    rintro ((x|x)|i)
    · exact L.src x
    · exact L.dst x
    · rfl
  dst := by
    rintro ((x|x)|i)
    · exact L.dst x
    · exact L.src x
    · rfl

theorem weight (x : Letter I' J') :
    (gamma q).deg (L.graded.a x) = (gamma r).deg x := by rcases x with (a|a)|i <;> rfl

theorem degree (w : List (Letter I' J')) :
    wordDegree (gamma q) (w.map L.graded.a) = wordDegree (gamma r) w := by
  simp only [wordDegree,List.map_map]
  rw [show ((gamma q).deg ∘ L.graded.a) = (gamma r).deg from funext L.weight]

#print axioms graded
#print axioms degree
end Relabel
end HigherReconstruction.PCDual.GZ
