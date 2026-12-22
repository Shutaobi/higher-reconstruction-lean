import HigherReconstruction.MoserEuler

/-! The finite raw coefficient averaging used in VdB (11.10).
Every marked position is counted, including positions giving identical
words. This lemma starts after grouping by positions: it makes no
comparison of the grouped sum to a differential or to a cyclic quotient. -/
noncomputable section
namespace HigherReconstruction.Moser
open scoped BigOperators
universe u
variable {k X : Type u} [Field k]

theorem vdbRawRotation_splits (P : Poly k X)
    (step : ∀ a : X, ∀ u : List X, P (a :: u) = P (u ++ [a]))
    (l r : List X) : P (l ++ r) = P (r ++ l) := by
  induction l generalizing r with
  | nil => simp only [List.nil_append, List.append_nil]
  | cons a l ih =>
    calc
      _ = P ((l ++ r) ++ [a]) := step a (l ++ r)
      _ = P (l ++ (r ++ [a])) := by rw [List.append_assoc]
      _ = P ((r ++ [a]) ++ l) := ih (r ++ [a])
      _ = _ := by simp only [List.append_assoc, List.singleton_append]

def vdbGroupedRawRotationCoeff (P : Poly k X) (a : X) (u : List X) : k :=
  ∑ j ∈ Finset.range (u.length + 1), P (u.drop j ++ a :: u.take j)

theorem vdbGroupedRawRotation_of_step (P : Poly k X)
    (step : ∀ a : X, ∀ u : List X, P (a :: u) = P (u ++ [a]))
    (a : X) (u : List X) :
    vdbGroupedRawRotationCoeff P a u = ((u.length + 1 : ℕ) : k) * P (a :: u) := by
  unfold vdbGroupedRawRotationCoeff
  calc
    _ = ∑ _j ∈ Finset.range (u.length + 1), P (a :: u) := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = P ((a :: u.take j) ++ u.drop j) :=
          vdbRawRotation_splits P step (u.drop j) (a :: u.take j)
        _ = P (a :: u) :=
          congrArg (fun v : List X => P (a :: v)) (List.take_append_drop j u)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem vdbGroupedRawRotation_normalized [CharZero k] (P : Poly k X)
    (step : ∀ a : X, ∀ u : List X, P (a :: u) = P (u ++ [a]))
    (a : X) (u : List X) :
    vdbGroupedRawRotationCoeff (((u.length + 1 : ℕ) : k)⁻¹ • P) a u = P (a :: u) := by
  have hn : ((u.length + 1 : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u.length)
  have hs (b : X) (v : List X) :
      (((u.length + 1 : ℕ) : k)⁻¹ • P) (b :: v) =
        (((u.length + 1 : ℕ) : k)⁻¹ • P) (v ++ [b]) := by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, step b v]
  rw [vdbGroupedRawRotation_of_step _ hs a u, Finsupp.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

#print axioms vdbRawRotation_splits
#print axioms vdbGroupedRawRotation_of_step
#print axioms vdbGroupedRawRotation_normalized
end HigherReconstruction.Moser
end
