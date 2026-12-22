import HigherReconstruction.ContactHKRShuffleLabels
import HigherReconstruction.DiagonalNormalSplit
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I]

abbrev Cell (I : Type) [Fintype I] (n : ℕ) :=
  {m : Option I → ℕ // m none ≤ 1 ∧ ∑ c, m c = n}

namespace Cell
variable (m : Cell I n)

def count (m : Cell I n) : Option I → ℕ := m.val

theorem once : m.count none ≤ 1 := m.property.left
theorem size : ∑ c, m.count c = n := m.property.right

theorem ext {m t : Cell I n} (h : m.count = t.count) : m = t := Subtype.ext h

def occ (m : Cell I n) : Fin n ≃ (Σ c : Option I, Fin (m.count c)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sigma];simp only [Fintype.card_fin,size])

def word (m : Cell I n) (i : Fin n) : Option I := (m.occ i).1

variable [DecidableEq I]

theorem card (c : Option I) : countColor m.word c = m.count c := by
  have H (w : Fin n → Option I) :
      countColor w c = ∑ i : Fin n, if w i = c then (1:ℕ) else 0 := by
    rw [countColor,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [H]
  let f (x : Σ t, Fin (m.count t)) := if x.1 = c then (1:ℕ) else 0
  change ∑ i, f (m.occ i) = _
  rw [Equiv.sum_comp m.occ f,Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · simp only [f,if_pos rfl,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  · intro t _ h
    simp only [f,if_neg h,sum_const_zero]
  · intro h;exact False.elim (h (mem_univ c))

omit [DecidableEq I] in
theorem unique (i j : Fin n) (hi : m.word i = none) (hj : m.word j = none) : i = j := by
  let u := m.occ i
  let v := m.occ j
  apply m.occ.injective
  change u.1 = none at hi
  change v.1 = none at hj
  change u = v
  suffices H : ∀ a b : Σ c, Fin (m.count c), a.1 = none → b.1 = none → a=b from H u v hi hj
  rintro ⟨a,i⟩ ⟨b,j⟩ e g
  change a=none at e
  change b=none at g
  subst a b
  have h := m.once
  congr 1
  exact Fin.ext (by omega)

omit [DecidableEq I] in
theorem exists_at (c : Option I) (h : 0 < m.count c) : ∃ p, m.word p = c :=
  ⟨m.occ.symm ⟨c,⟨0,h⟩⟩,by rw [word,Equiv.apply_symm_apply]⟩

theorem permutes (w : Fin n → Option I) (h : countColor w = m.count) :
    ∃ π : Equiv.Perm (Fin n), w = m.word ∘ π := by
  classical
  let e : ∀ c, Fiber w c ≃ Fiber m.word c := fun c => Fintype.equivOfCardEq (by
    rw [← countColor_fiber,← countColor_fiber,h,m.card])
  exact ⟨Equiv.ofFiberEquiv e,funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

#print axioms card
#print axioms unique
#print axioms permutes
end Cell
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
