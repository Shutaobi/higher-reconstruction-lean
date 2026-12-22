import HigherReconstruction.OddRoofPolyPath
/-! Inversion counts for the chosen total order. These are exactly
the counts in the coefficient wedge and contraction. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


def belowCount (z : Labels I) (i : Option I) (a : Finset (Option I)) : ℕ :=
  (a.filter fun j => z j < z i).card

def aboveCount (z : Labels I) (i : Option I) (a : Finset (Option I)) : ℕ :=
  (a.filter fun j => z i < z j).card

variable (z : Labels I) {i j : Option I} {a b t : Finset (Option I)}

theorem partition (h : i ∉ a) :
    belowCount z i a + aboveCount z i a = a.card := by
  have eq : a.filter (fun j => ¬ z j < z i) = a.filter (fun j => z i < z j) := by
    ext x
    rw [mem_filter,mem_filter]
    constructor
    · rintro ⟨hx,hn⟩
      have e : z i ≠ z x := fun u => h ((z.injective u).symm ▸ hx)
      exact ⟨hx,lt_of_le_of_ne (not_lt.mp hn) e⟩
    exact fun r => ⟨r.1,not_lt.mpr r.2.le⟩
  unfold belowCount aboveCount
  rw [← eq]
  simpa using Finset.sum_filter_add_sum_filter_not a (fun j => z j < z i) (fun _ => 1 : Option I → ℕ)

variable [DecidableEq I]

theorem below_union (i : Option I) (h : Disjoint a b) :
    belowCount z i (a ∪ b) = belowCount z i a + belowCount z i b := by
  unfold belowCount
  rw [filter_union,card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

theorem below_insert (i : Option I) (h : j ∉ a) :
    belowCount z i (insert j a) = (if z j < z i then 1 else 0) + belowCount z i a := by
  rw [← singleton_union,below_union z i (disjoint_singleton_left.mpr h)]
  unfold belowCount
  rw [Finset.filter_singleton]
  split <;> simp

theorem cross_union_left (h : Disjoint a b) (t : Finset (Option I)) :
    cross (order z) (a ∪ b) t = cross (order z) a t + cross (order z) b t :=
  Finset.sum_union h

theorem cross_union_right (t : Finset (Option I)) (h : Disjoint a b) :
    cross (order z) t (a ∪ b) = cross (order z) t a + cross (order z) t b := by
  unfold cross
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => below_union z i h)

theorem cross_insert_left (h : i ∉ a) (b : Finset (Option I)) :
    cross (order z) (insert i a) b = belowCount z i b + cross (order z) a b :=
  Finset.sum_insert h

theorem cross_insert_right (a : Finset (Option I)) (h : i ∉ b) :
    cross (order z) a (insert i b) = aboveCount z i a + cross (order z) a b := by
  rw [← singleton_union,cross_union_right z a (disjoint_singleton_left.mpr h)]
  congr 1
  unfold cross
  calc
    _ = ∑ x ∈ a, if z i < z x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.filter_singleton]
      unfold order
      split <;> simp
    _ = _ := by rw [← Finset.sum_filter]; simp [aboveCount]

theorem cross_flip (h : Disjoint a b) :
    cross (order z) a b + cross (order z) b a = a.card * b.card := by
  induction a using Finset.induction_on with
  | empty => simp [cross]
  | @insert i a hi ih =>
    obtain ⟨hib,hab⟩ := Finset.disjoint_insert_left.mp h
    rw [cross_insert_left z hi,cross_insert_right z b hi,
      card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
    have h₁ := partition z hib
    have h₂ := ih hab
    omega

#print axioms partition
#print axioms below_union
#print axioms below_insert
#print axioms cross_union_left
#print axioms cross_union_right
#print axioms cross_insert_left
#print axioms cross_insert_right
#print axioms cross_flip
end HigherReconstruction.OddRoof.DiscChart.Weight
