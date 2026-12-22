import HigherReconstruction.HHBarLiftConstruct

/-!
# §4: stabilization for a length-filtered family of coefficient problems

Each step may choose any extension, but must preserve the previously
fixed coefficients. A single limiting array agrees with a finite
solution on all words through any given length. No finiteness of the
alphabet, dimensional bound or topological completeness is needed.
-/
noncomputable section
namespace HigherReconstruction.HHBarMap.DGSide.Lift
universe u v w

theorem coherent {I : Type u} {C : Type v} {E : Type w}
    (valid : ℕ → C → Prop) (coord : C → List I → E)
    (init : ∃ a, valid 0 a)
    (step : ∀ n a, valid n a → ∃ b, valid (n+1) b ∧
      ∀ w : List I, w.length ≤ n → coord b w = coord a w) :
    ∃ l : List I → E, ∀ n, ∃ a, valid n a ∧ ∀ w : List I, w.length ≤ n → l w = coord a w := by
  classical
  let D (n : ℕ) := {a : C // valid n a}
  let next (n : ℕ) (a : D n) : D (n+1) :=
    ⟨(step n a.val a.property).choose,(step n a.val a.property).choose_spec.1⟩
  let s : ∀ n, D n := Nat.rec (motive:=D) ⟨init.choose,init.choose_spec⟩ next
  have stable (w : List I) (n : ℕ) (hn : w.length ≤ n) :
      coord (s n).val w = coord (s w.length).val w := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact ((step j (s j).val (s j).property).choose_spec.2 w hj).trans ih
  refine ⟨fun w => coord (s w.length).val w, fun n => ⟨(s n).val,(s n).property,?_⟩⟩
  exact fun w hw => (stable w n hw).symm

#print axioms coherent
end HigherReconstruction.HHBarMap.DGSide.Lift
