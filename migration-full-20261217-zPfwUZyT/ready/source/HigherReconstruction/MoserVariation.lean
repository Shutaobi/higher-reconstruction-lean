import HigherReconstruction.MoserProducts

/-!
# Cyclic derivative from actual word variations

Expand the first-order change by replacing one letter with an assigned
polynomial. The trace of this insertion is the cyclic derivative
paired with the assigned replacement. This holds with the literal
cyclic quotient, before imposing any truncation.
-/

noncomputable section
namespace HigherReconstruction.Moser

open Finset

variable {k X : Type*} [Field k] [Fintype X] [DecidableEq X]

def variationWord (D : X → Poly k X) : List X → Poly k X
  | [] => 0
  | x :: u => cat k X (D x) (word k u) + cat k X (word k [x]) (variationWord D u)

def variation (D : X → Poly k X) : Poly k X →ₗ[k] Poly k X :=
  Finsupp.linearCombination k (variationWord D)

omit [Fintype X] [DecidableEq X] in
@[simp] theorem variation_word (D : X → Poly k X) (u : List X) :
    variation D (word k u) = variationWord D u := by simp [variation, word]

theorem variation_trace_aux (D : X → Poly k X) (u a : List X) :
    trace k X (cat k X (word k a) (variationWord D u)) =
      ∑ i : X, trace k X (cat k X (D i) (cuts k i u a)) := by
  induction u generalizing a with
  | nil => simp [variationWord, cuts]
  | cons x u ih =>
      rw [variationWord, map_add, map_add]
      have first :
          trace k X (cat k X (word k a) (cat k X (D x) (word k u))) =
            trace k X (cat k X (D x) (word k (u ++ a))) := by
        rw [cat_trace (word k a), cat_assoc, cat_word]
      rw [first, ← cat_assoc, cat_word, ih]
      simp only [cuts, map_add]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))

omit [Fintype X] [DecidableEq X] in
theorem cat_empty_left (p : Poly k X) : cat k X (word k []) p = p := by
  induction p using word_ind with
  | one v => simp
  | zero => simp
  | add p q hp hq => rw [map_add (cat k X (word k [])), hp, hq]
  | smul a p hp => rw [map_smul (cat k X (word k [])), hp]

theorem variation_trace (D : X → Poly k X) (p : Poly k X) :
    trace k X (variation D p) =
      ∑ i : X, trace k X (cat k X (D i) (deriv k i p)) := by
  induction p using word_ind with
  | one u =>
      simp only [variation_word, deriv_word]
      rw [← variation_trace_aux D u [], cat_empty_left]
  | zero => simp
  | add p q hp hq =>
      rw [map_add (variation D), map_add (trace k X), hp, hq, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_add (deriv k i), map_add (cat k X (D i)), map_add (trace k X)]
  | smul a p hp =>
      rw [map_smul (variation D), map_smul (trace k X), hp, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul (deriv k i), map_smul (cat k X (D i)), map_smul (trace k X)]

theorem traceVariation_kills_comm (D : X → Poly k X) :
    comm k X ≤ LinearMap.ker ((trace k X).comp (variation D)) := by
  intro p hp
  change trace k X (variation D p) = 0
  rw [variation_trace]
  apply Finset.sum_eq_zero
  intro i _
  have hz := deriv_kills_comm (k := k) i hp
  change deriv k i p = 0 at hz
  simp [hz]

omit [Fintype X] [DecidableEq X] in
theorem trace_sandwich (a p b : Poly k X) :
    trace k X (cat k X (cat k X a p) b) =
      trace k X (cat k X (cat k X b a) p) := by
  rw [cat_trace (cat k X a p) b, ← cat_assoc]

#print axioms variation_trace
#print axioms traceVariation_kills_comm
#print axioms trace_sandwich

end HigherReconstruction.Moser
