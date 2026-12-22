import HigherReconstruction.D5GeoCechSquare

/-! The ordered Čech terms only use nonempty slots.  Their actual face
maps do not require pretending the empty intersection (the whole scheme)
is another affine chart. Extend to the existing total interface by zero
on maps whose source slot is empty; those maps never enter delta. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {B : Type u} [CommRing B] {m : ℕ}
variable {E : Finset (Fin m) → Type u} [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]

structure NonemptyStrictRestrictions where
  restrict : ∀ {s t : Finset (Fin m)}, s.Nonempty → s ⊆ t → E s →ₗ[B] E t
  trans : ∀ {s t v : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s ⊆ t) (j : t ⊆ v) (x : E s),
    restrict ht j (restrict hs h x) = restrict hs (h.trans j) x

namespace NonemptyStrictRestrictions
variable (R : NonemptyStrictRestrictions (B:=B) (E:=E))

def asStrict : StrictRestrictions (B:=B) (E:=E) where
  restrict := fun {s _} h => if hs : s.Nonempty then R.restrict hs h else 0
  trans := by
    intro s t v h j x
    change (if ht : t.Nonempty then R.restrict ht j else 0)
      ((if hs : s.Nonempty then R.restrict hs h else 0) x) =
      (if hs : s.Nonempty then R.restrict hs (h.trans j) else 0) x
    by_cases hs : s.Nonempty
    · have ht : t.Nonempty := hs.mono h
      simp only [dif_pos hs, dif_pos ht]
      exact R.trans hs ht h j x
    · simp only [dif_neg hs, LinearMap.zero_apply, map_zero]

theorem asStrict_restrict_of_nonempty {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t) :
    R.asStrict.restrict h = R.restrict hs h :=
  dif_pos hs

theorem original_delta_only_nonempty (n : ℕ)
    (x : Slots E n) (s : Intersection m (n+1)) (i : Face s.val) :
    R.asStrict.edges s.val i (x (face s i)) =
      R.restrict
        (Finset.card_pos.mp (by
          have degree : (s.val.erase i.val).card = n+1 := (face s i).property
          exact degree.symm ▸ Nat.succ_pos n))
        (Finset.erase_subset i.val s.val) (x (face s i)) := by
  have hs : (face s i).val.Nonempty :=
    Finset.card_pos.mp (by rw [(face s i).property]; exact Nat.succ_pos n)
  change R.asStrict.restrict (Finset.erase_subset i.val s.val) (x (face s i)) = _
  exact LinearMap.congr_fun (R.asStrict_restrict_of_nonempty hs (Finset.erase_subset i.val s.val)) _

theorem nonempty_original_delta_square (n : ℕ) :
    (delta R.asStrict.edges (n+1)).comp (delta R.asStrict.edges n) = 0 :=
  R.asStrict.delta_square n

#print axioms asStrict
#print axioms asStrict_restrict_of_nonempty
#print axioms original_delta_only_nonempty
#print axioms nonempty_original_delta_square
end NonemptyStrictRestrictions
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
