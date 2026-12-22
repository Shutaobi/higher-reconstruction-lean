import HigherReconstruction.KWActive
import HigherReconstruction.KRShiftRows
/-! A singleton cell with zero twist in the chosen minimal model has
literal zero differential. The selected signed return is tested against
the actual diagonal identity in just that active slot. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5100
namespace ActiveRows

open ContactDescent.Small
theorem zero_insert (m : Ops k A) (b a : List (Mat k A N)) (i j : Fin N) (w : List A) :
    contract m (b ++ [0] ++ a) i j w = 0 := by
  obtain ⟨l,e⟩ := slot m b a i j w
  exact (e 0).symm.trans (map_zero l)

theorem one_contract (m : Ops k A) (x : Mat k A N) (i j : Fin N) :
    contract m [x] i j [] = evaluate m [] [x i j] := by
  rw [contract,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [contract,ite_true,evaluate]
  · intro r _ hr
    simp [contract,hr,Finsupp.linearCombination_apply,Finsupp.sum]

theorem zero_diff (m : Ops k A) {g : A → ℤ} (z : Minimal g m) (x : Mat k A N) :
    diff m 0 0 x = 0 := by
  funext i j
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  cases p with
  | succ p =>
    rw [List.replicate_succ]
    exact zero_insert m [] (List.replicate p 0 ++ [x] ++ List.replicate q 0) i j []
  | zero =>
    cases q with
    | succ q =>
      rw [List.replicate_succ]
      exact zero_insert m [x] (List.replicate q 0) i j []
    | zero =>
      change contract m [x] i j [] = 0
      rw [one_contract]
      change Finsupp.linearCombination k (fun a => m [a]) (x i j) = 0
      have h : (fun a => m [a]) = 0 := funext z.unary
      rw [h]
      simp

theorem singleton_return {m : Ops k A} {g : A → ℤ} (z : Minimal g m)
    {δ ε x y h u : Mat k A N} (d : δ = 0)
    (b : diff m δ δ h = comp m δ ε δ x y - u) :
    comp m 0 ε 0 x y = u := by
  subst δ
  rw [zero_diff _ z] at b
  exact sub_eq_zero.mp b.symm

theorem off_slot {L : Layout O N} {H : Incidence A O}
    {i : Fin 4} {r : Fin N} {x : Mat k A N}
    (s : L.active i = {r}) (a : L.Typed H i i x) {p q : Fin N}
    (h : ¬ (p = r ∧ q = r)) : x p q = 0 := by
  ext b
  apply Finsupp.notMem_support_iff.mp
  intro hb
  have e := a p q b hb
  exact h (by simpa only [s,Finset.mem_singleton] using And.intro e.1 e.2.1)

theorem singleton_eq {L : Layout O N} {H : Incidence A O}
    {i : Fin 4} {r : Fin N} {x : Mat k A N}
    (s : L.active i = {r}) (a : L.Typed H i i x) (b : A) :
    x = atom r r b ↔ x r r = Finsupp.single b 1 := by
  constructor
  · rintro rfl
    simp [atom]
  intro eq
  funext p q
  by_cases h : p = r ∧ q = r
  · obtain ⟨rfl,rfl⟩ := h
    simpa only [atom,ite_true] using eq
  · rw [off_slot s a h]
    by_cases e : r = p
    · have f : r ≠ q := fun f => h ⟨e.symm,f.symm⟩
      rw [atom,if_pos e,if_neg f]
    · simp [atom,e]

#print axioms zero_insert
#print axioms one_contract
#print axioms zero_diff
#print axioms singleton_return
#print axioms off_slot
#print axioms singleton_eq
end ActiveRows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
