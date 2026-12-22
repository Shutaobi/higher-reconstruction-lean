import HigherReconstruction.CompletedPathProduct

/-! A literal cut sum supported at one prefix length evaluates at that
unique prefix/suffix pair. No tensor comparison or completion is used. -/
namespace HigherReconstruction.CompletedPathProduct

universe u v
variable {A : Type u} {R : Type v} [AddMonoid R]

theorem sumCuts_only_prefixLength (n : ℕ) (w : List A) (f : List A → List A → R)
    (hn : n ≤ w.length) (h : ∀ l r, l ++ r = w → l.length ≠ n → f l r = 0) :
    sumCuts f w = f (w.take n) (w.drop n) := by
  induction n generalizing w f with
  | zero =>
    cases w with
    | nil => rfl
    | cons a w =>
      have h0 : sumCuts (fun l r => f (a :: l) r) w = 0 := by
        rw [sumCuts_congr (g:=fun _ _ => 0) w, sumCuts_zero]
        intro l r hlr
        exact h (a :: l) r (congrArg (List.cons a) hlr) (Nat.succ_ne_zero _)
      change f [] (a :: w) + sumCuts (fun l r => f (a :: l) r) w = f [] (a :: w)
      rw [h0, add_zero]
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | cons a w =>
      have hz : f [] (a :: w) = 0 := h [] (a :: w) rfl (fun he => Nat.succ_ne_zero n he.symm)
      change f [] (a :: w) + sumCuts (fun l r => f (a :: l) r) w =
        f (a :: w.take n) (w.drop n)
      rw [hz, zero_add]
      exact ih w (fun l r => f (a :: l) r) (Nat.le_of_succ_le_succ hn)
        (fun l r hlr hln => h (a :: l) r (congrArg (List.cons a) hlr)
          (fun he => hln (Nat.succ.inj he)))

#print axioms sumCuts_only_prefixLength
end HigherReconstruction.CompletedPathProduct
