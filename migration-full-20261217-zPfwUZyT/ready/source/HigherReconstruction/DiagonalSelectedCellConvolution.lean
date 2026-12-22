import HigherReconstruction.PeifferCountBar
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

/-- Evaluate the actual operation table on finitely supported inputs;
the word of basis letters is accumulated left to right. -/
def evaluate (m : Ops k A) : List A → List (Letters k A) → Letters k A
  | w, [] => m w
  | w, x::xs => Finsupp.linearCombination k (fun a => evaluate m (w++[a]) xs) x

theorem row_smul (f : k →+* h) (t : k) (x : Letters k A) :
    rowChange f A (t • x) = f t • rowChange f A x := by
  ext a
  exact map_mul f _ _

theorem evaluate_map (f : k →+* h) (m : Ops k A) (w : List A) (xs : List (Letters k A)) :
    rowChange f A (evaluate m w xs) =
      evaluate (ops f m) w (xs.map (rowChange f A)) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    change rowChange f A (Finsupp.linearCombination k (fun a => evaluate m (w++[a]) xs) x) =
      Finsupp.linearCombination h (fun a => evaluate (ops f m) (w++[a]) (xs.map (rowChange f A))) (rowChange f A x)
    exact comb_change f (rowChange f A) (row_smul f) _ _ (by intro a; simpa only [Finsupp.linearCombination_single,one_smul] using ih (w++[a])) x

/-- A finite matrix path contraction, including the degree signs in m
of the selected shift model. Rectangular shapes can be included in one
finite direct sum by extending the rows by zero. -/
def contract {V : Type} [Fintype V] (m : Ops k A)
    (part : List (V → V → Letters k A)) (i j : V) (w : List A := []) :
    Letters k A :=
  match part with
  | [] => if i = j then m w else 0
  | a::l => ∑ v : V, Finsupp.linearCombination k
      (fun c => contract m l v j (w++[c])) (a i v)

def matChange {V : Type} (f : k →+* h) (x : V → V → Letters k A) : V → V → Letters h A :=
  fun i j => rowChange f A (x i j)

theorem contract_map {V : Type} [Fintype V] (f : k →+* h) (m : Ops k A)
    (part : List (V → V → Letters k A)) (i j : V) (w : List A) :
    rowChange f A (contract m part i j w) =
      contract (ops f m) (part.map (matChange f)) i j w := by
  induction part generalizing i j w with
  | nil => by_cases e : i=j <;> simp [contract,e,ops]
  | cons a l ih =>
    simp only [contract,List.map_cons,map_sum]
    apply Finset.sum_congr rfl
    intro v _
    apply comb_change f (rowChange f A) (row_smul f) _ _
    intro c
    simpa only [Finsupp.linearCombination_single,one_smul] using ih v j (w++[c])

theorem prefix_vanish {N : ℕ} (m : Ops k A) (δ : Fin N → Fin N → Letters k A)
    (hδ : ∀ i j, j ≤ i → δ i j = 0) (n : ℕ) (l : List (Fin N → Fin N → Letters k A))
    (i j : Fin N) (w : List A) (h : N ≤ i.val+n) :
    contract m (List.replicate n δ ++ l) i j w = 0 := by
  induction n generalizing i w with
  | zero => omega
  | succ n hn =>
    simp only [List.replicate_succ,List.cons_append,contract]
    apply Finset.sum_eq_zero
    intro v _
    by_cases e : v ≤ i
    · rw [hδ i v e,map_zero]
    · have p : N ≤ v.val+n := by
        have t : i.val < v.val := (Fin.lt_iff_val_lt_val).mp (lt_of_not_ge e)
        omega
      have H : (fun c => contract m (List.replicate n δ ++ l) v j (w++[c])) = 0 := by
        funext c
        exact hn v (w++[c]) p
      rw [H]
      simp

theorem bounded_twist {N : ℕ} (m : Ops k A) (δ : Fin N → Fin N → Letters k A)
    (hδ : ∀ i j, j ≤ i → δ i j = 0) {n : ℕ} (hn : N ≤ n) (i j : Fin N) :
    contract m (List.replicate n δ) i j [] = 0 := by
  simpa only [List.append_nil] using prefix_vanish m δ hδ n [] i j [] (by omega)

#print axioms prefix_vanish
#print axioms bounded_twist
#print axioms evaluate_map
#print axioms contract_map
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
