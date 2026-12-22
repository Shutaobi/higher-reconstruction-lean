import HigherReconstruction.D5GeoMOVHilbert
import Mathlib.Tactic.IntervalCases

/-! The coefficient identity of MOV (2.3.b) on the actual D₅ vertex order. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.MOV
open scoped BigOperators
universe u

def shift (d : ℕ → V → V → ℤ) (k n : ℕ) (i j : V) : ℤ :=
  if k ≤ n then d (n-k) i j else 0

def numerator (n : ℕ) (i j : V) : ℤ :=
  (if n=0 ∧ i=j then 1 else 0) + (if n=8 ∧ i=reflect j then 1 else 0)

def Cleared (d : ℕ → V → V → ℤ) : Prop :=
  ∀ n i j, d n i j + shift d 2 n i j - adjacent (fun r => shift d 1 n i r) j =
    numerator n i j

def coefficientTable : Fin 7 → V → V → ℤ :=
  ![![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]],![![0,1,0,0,0],![1,0,1,0,0],![0,1,0,1,1],![0,0,1,0,0],![0,0,1,0,0]],![![0,0,1,0,0],![0,1,0,1,1],![1,0,2,0,0],![0,1,0,0,1],![0,1,0,1,0]],![![0,0,0,1,1],![0,0,2,0,0],![0,2,0,1,1],![1,0,1,0,0],![1,0,1,0,0]],![![0,0,1,0,0],![0,1,0,1,1],![1,0,2,0,0],![0,1,0,1,0],![0,1,0,0,1]],![![0,1,0,0,0],![1,0,1,0,0],![0,1,0,1,1],![0,0,1,0,0],![0,0,1,0,0]],![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,1],![0,0,0,1,0]]]

def canonical (n : ℕ) (i j : V) : ℤ :=
  if h : n < 7 then coefficientTable ⟨n,h⟩ i j else 0

theorem canonical_cleared : Cleared canonical := by
  intro n i j
  by_cases h : n ≤ 8
  · interval_cases n <;> fin_cases i <;> fin_cases j <;> decide
  · have h7 : ¬ n < 7 := by omega
    have h8 : ¬ n=8 := by omega
    have h0 : ¬ n=0 := by omega
    have h1 : 1≤n := by omega
    have h2 : 2≤n := by omega
    have h7a : ¬ n-1 < 7 := by omega
    have h7b : ¬ n-2 < 7 := by omega
    fin_cases j <;> simp [canonical,shift,numerator,adjacent,h7,h8,h0,h1,h2,h7a,h7b]

theorem shift_eq {d e : ℕ → V → V → ℤ} {k n : ℕ} (hk : 0 < k)
    (h : ∀ m < n, ∀ i j, d m i j = e m i j) (i j : V) :
    shift d k n i j = shift e k n i j := by
  unfold shift
  split
  · exact h _ (by omega) i j
  · rfl

theorem coefficient_unique {d : ℕ → V → V → ℤ} (h : Cleared d) :
    d = canonical := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    funext i j
    have k₁ : (fun r => shift d 1 n i r) = fun r => shift canonical 1 n i r :=
      funext fun r => shift_eq (by decide : 0 < 1)
        (fun m hm a b => congrFun (congrFun (ih m hm) a) b) i r
    have k₂ : shift d 2 n i j = shift canonical 2 n i j :=
      shift_eq (by decide : 0 < 2) (fun m hm a b => congrFun (congrFun (ih m hm) a) b) i j
    have left := h n i j
    have right := canonical_cleared n i j
    rw [k₁,k₂] at left
    omega

theorem no_high_degree {d : ℕ → V → V → ℤ} (h : Cleared d) {n : ℕ} (hn : 7 ≤ n)
    (i j : V) : d n i j = 0 := by rw [coefficient_unique h,canonical,dif_neg (by omega)]

theorem top_coefficient (i j : V) :
    canonical 6 i j = if i = reflect j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

#print axioms coefficient_unique
#print axioms no_high_degree
#print axioms top_coefficient
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.MOV

