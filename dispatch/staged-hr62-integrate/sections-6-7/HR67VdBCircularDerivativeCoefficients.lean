import HigherReconstruction.MoserEuler
import HigherReconstruction.CompletedPathProduct

/-! VdB (10.9) at one ordinary path coefficient. A cut at a marked
occurrence of the arrow reads the suffix followed by the prefix. A
word with several such positions contributes once at each position. -/
noncomputable section
namespace HigherReconstruction.Moser
open CompletedPathProduct (sumCuts sumCuts_congr)
open scoped Classical BigOperators
universe u
variable {k X : Type u} [Field k] [DecidableEq X]

/-- Content of the circular cut at each suffix of the word being scanned. -/
def vdbCircularOccurrence (a : X) (prefix output : List X) (u : List X) : k :=
  sumCuts (fun left right =>
    match right with
    | [] => 0
    | x :: tail => if a = x ∧ output = tail ++ (prefix ++ left) then 1 else 0) u

private theorem vdbWordCoeff (v w : List X) :
    word k v w = if w = v then (1 : k) else 0 := by
  by_cases h : w = v
  · subst v
    simp [word]
  · rw [if_neg h]
    exact Finsupp.single_eq_of_ne h

theorem cuts_coeff_vdbCircularOccurrence (a : X) (u prefix output : List X) :
    cuts k a u prefix output = vdbCircularOccurrence (k:=k) a prefix output u := by
  induction u generalizing prefix with
  | nil => rfl
  | cons x u ih =>
      change ((if a = x then word k (u ++ prefix) else 0) : Poly k X) output +
          cuts k a u (prefix ++ [x]) output =
        (if a = x ∧ output = u ++ (prefix ++ []) then (1 : k) else 0) +
          sumCuts (fun left right =>
            match right with
            | [] => 0
            | y :: tail => if a = y ∧ output = tail ++ (prefix ++ (x :: left)) then 1 else 0) u
      have hhead : ((if a = x then word k (u ++ prefix) else 0) : Poly k X) output =
          if a = x ∧ output = u ++ (prefix ++ []) then (1 : k) else 0 := by
        by_cases h : a = x
        · rw [if_pos h, vdbWordCoeff]
          simp only [h, true_and, List.append_nil]
        · simp [h]
      rw [hhead, ih (prefix ++ [x])]
      refine congrArg (fun y : k =>
        (if a = x ∧ output = u ++ (prefix ++ []) then (1 : k) else 0) + y) ?_
      unfold vdbCircularOccurrence
      apply sumCuts_congr
      intro left right _
      cases right with
      | nil => rfl
      | cons y tail =>
          have happend : (prefix ++ [x]) ++ left = prefix ++ (x :: left) :=
            List.append_assoc prefix [x] left
          change (if a = y ∧ output = tail ++ ((prefix ++ [x]) ++ left) then (1 : k) else 0) =
            if a = y ∧ output = tail ++ (prefix ++ (x :: left)) then (1 : k) else 0
          rw [happend]

/-- The finite sum on one homogeneous potential piece, with all cyclic
occurrences counted and no division by the word length. -/
def vdbCyclicDerivativeCoeff (a : X) (P : Poly k X) (w : List X) : k :=
  P.sum (fun u c => c * vdbCircularOccurrence (k:=k) a [] w u)

theorem deriv_coeff_vdbCyclicDerivative (a : X) (P : Poly k X) (w : List X) :
    deriv k a P w = vdbCyclicDerivativeCoeff a P w := by
  rw [deriv, Finsupp.linearCombination_apply, vdbCyclicDerivativeCoeff]
  change (∑ u ∈ P.support, P u • cuts k a u []) w =
    ∑ u ∈ P.support, P u * vdbCircularOccurrence (k:=k) a [] w u
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finsupp.smul_apply, smul_eq_mul, cuts_coeff_vdbCircularOccurrence]

#print axioms cuts_coeff_vdbCircularOccurrence
#print axioms deriv_coeff_vdbCyclicDerivative
end HigherReconstruction.Moser
end
