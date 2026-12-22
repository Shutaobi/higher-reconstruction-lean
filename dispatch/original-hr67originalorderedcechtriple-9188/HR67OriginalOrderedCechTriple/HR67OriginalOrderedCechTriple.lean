import HigherReconstruction.D5GeoCechRestrictions

/-! Read the project's existing signed δ₁ on one ordered three-element
slot. The actual erased indices are bc, ac and ab, and the sum is in
the original target section module. This neither introduces cohomology
nor replaces the restrictions by new maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {m : ℕ} (a b c : Fin m) (hab : a < b) (hbc : b < c)

private theorem originalOrderedTriple_insert_empty (i : Fin m) :
    insert i (∅ : Finset (Fin m)) = {i} := by
  ext j
  simp

private theorem orderedTriple_head_notMem (h : a < b) (k : b < c) :
    a ∉ ({b,c} : Finset (Fin m)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h.ne, (h.trans k).ne⟩

def originalOrderedTripleSlot : Intersection m 2 :=
  ⟨{a,b,c}, by
    rw [Finset.card_insert_of_notMem (orderedTriple_head_notMem a b c hab hbc),
      Finset.card_pair hbc.ne]⟩

def originalOrderedTripleFirst : Face (originalOrderedTripleSlot a b c hab hbc).val :=
  ⟨a, by change a ∈ ({a,b,c} : Finset (Fin m)); simp⟩

def originalOrderedTripleMiddle : Face (originalOrderedTripleSlot a b c hab hbc).val :=
  ⟨b, by change b ∈ ({a,b,c} : Finset (Fin m)); simp⟩

def originalOrderedTripleLast : Face (originalOrderedTripleSlot a b c hab hbc).val :=
  ⟨c, by change c ∈ ({a,b,c} : Finset (Fin m)); simp⟩

theorem originalOrderedTriple_erase :
    let q := originalOrderedTripleSlot a b c hab hbc
    (face q (originalOrderedTripleFirst a b c hab hbc)).val = {b,c} ∧
      (face q (originalOrderedTripleMiddle a b c hab hbc)).val = {a,c} ∧
      (face q (originalOrderedTripleLast a b c hab hbc)).val = {a,b} := by
  refine ⟨?_, ?_, ?_⟩
  · change ({a,b,c} : Finset (Fin m)).erase a = {b,c}
    exact Finset.erase_insert (orderedTriple_head_notMem a b c hab hbc)
  · change ({a,b,c} : Finset (Fin m)).erase b = {a,c}
    rw [Finset.erase_insert_of_ne hab.ne, Finset.erase_insert]
    simpa only [Finset.mem_singleton] using hbc.ne
  · change ({a,b,c} : Finset (Fin m)).erase c = {a,b}
    rw [Finset.erase_insert_of_ne (hab.trans hbc).ne, Finset.erase_insert_of_ne hbc.ne,
      Finset.erase_singleton, originalOrderedTriple_insert_empty]

private theorem originalOrderedTriple_univ :
    (Finset.univ : Finset (Face (originalOrderedTripleSlot a b c hab hbc).val)) =
      {originalOrderedTripleFirst a b c hab hbc, originalOrderedTripleMiddle a b c hab hbc,
        originalOrderedTripleLast a b c hab hbc} := by
  ext i
  simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  have h : i.val ∈ ({a,b,c} : Finset (Fin m)) := i.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

theorem originalOrderedTriple_signs :
    let s := (originalOrderedTripleSlot a b c hab hbc).val
    sign s a = 1 ∧ sign s b = -1 ∧ sign s c = 1 := by
  have hac := hab.trans hbc
  have hba : ¬ b < a := not_lt_of_ge hab.le
  have hca : ¬ c < a := not_lt_of_ge hac.le
  have hcb : ¬ c < b := not_lt_of_ge hbc.le
  refine ⟨?_, ?_, ?_⟩
  · change (-1 : ℤ) ^ (({a,b,c} : Finset (Fin m)).filter (fun i => i < a)).card = 1
    simp only [Finset.filter_insert, Finset.filter_singleton, lt_irrefl, hba, hca, if_false,
      Finset.card_empty, pow_zero]
  · change (-1 : ℤ) ^ (({a,b,c} : Finset (Fin m)).filter (fun i => i < b)).card = -1
    simp only [Finset.filter_insert, Finset.filter_singleton, hab, lt_irrefl, hcb, if_true, if_false,
      originalOrderedTriple_insert_empty, Finset.card_singleton, pow_one]
  · change (-1 : ℤ) ^ (({a,b,c} : Finset (Fin m)).filter (fun i => i < c)).card = 1
    have h : (({a,b,c} : Finset (Fin m)).filter (fun i => i < c)).card = 2 := by
      simp only [Finset.filter_insert, Finset.filter_singleton, hac, hbc, lt_irrefl,
        if_true, if_false, originalOrderedTriple_insert_empty, Finset.card_pair hab.ne]
    calc
      _ = (-1 : ℤ) ^ 2 := congrArg (fun k : ℕ => (-1 : ℤ) ^ k) h
      _ = _ := by decide

variable {B : Type u} [CommRing B] {E : Finset (Fin m) → Type u}
  [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]

theorem originalOrderedTriple_delta₁ (r : Restrictions (B := B) E) (x : Slots E 1) :
    let q := originalOrderedTripleSlot a b c hab hbc
    let i := originalOrderedTripleFirst a b c hab hbc
    let j := originalOrderedTripleMiddle a b c hab hbc
    let k := originalOrderedTripleLast a b c hab hbc
    delta r 1 x q =
      r q.val i (x (face q i)) - r q.val j (x (face q j)) + r q.val k (x (face q k)) := by
  let q := originalOrderedTripleSlot a b c hab hbc
  let i := originalOrderedTripleFirst a b c hab hbc
  let j := originalOrderedTripleMiddle a b c hab hbc
  let k := originalOrderedTripleLast a b c hab hbc
  have hij : i ≠ j := fun e => hab.ne (congrArg Subtype.val e)
  have hik : i ≠ k := fun e => (hab.trans hbc).ne (congrArg Subtype.val e)
  have hjk : j ≠ k := fun e => hbc.ne (congrArg Subtype.val e)
  have hi : i ∉ ({j,k} : Finset (Face q.val)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij, hik⟩
  have hU : (Finset.univ : Finset (Face q.val)) = {i,j,k} :=
    originalOrderedTriple_univ a b c hab hbc
  have hs := originalOrderedTriple_signs a b c hab hbc
  have hsi : sign q.val i.val = 1 := hs.1
  have hsj : sign q.val j.val = -1 := hs.2.1
  have hsk : sign q.val k.val = 1 := hs.2.2
  change delta r 1 x q =
    r q.val i (x (face q i)) - r q.val j (x (face q j)) + r q.val k (x (face q k))
  rw [delta_apply, hU, Finset.sum_insert hi, Finset.sum_pair hjk]
  simp only [hsi, hsj, hsk, one_zsmul, neg_zsmul, sub_eq_add_neg, add_assoc]

#print axioms originalOrderedTriple_erase
#print axioms originalOrderedTriple_signs
#print axioms originalOrderedTriple_delta₁
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
