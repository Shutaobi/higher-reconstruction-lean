import D5ActualCechNonemptyFaces

/-! Finite ordered signed sums respect an already specified
equivalence of genuine nonempty-slot diagrams. This source
isolates the combinatorics from any heavy scheme reductions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {B : Type u} [CommRing B] {m : ℕ}
variable {E F : Finset (Fin m) → Type u}
  [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]
  [∀ s, AddCommGroup (F s)] [∀ s, Module B (F s)]

def actualTraceDiagramDegreeEquiv
    (e : ∀ s, s.Nonempty → E s ≃ₗ[B] F s) (n : ℕ) :
    Slots E n ≃ₗ[B] Slots F n :=
  LinearEquiv.piCongrRight fun s : Intersection m n =>
    e s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos n))

theorem actualTraceDiagramDegreeEquiv_delta
    (R : NonemptyStrictRestrictions (B := B) (E := E))
    (D : NonemptyStrictRestrictions (B := B) (E := F))
    (e : ∀ s, s.Nonempty → E s ≃ₗ[B] F s)
    (read : ∀ {s t} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t) (x : E s),
      D.restrict hs h (e s hs x) = e t ht (R.restrict hs h x))
    (n : ℕ) (x : Slots E n) :
    delta D.asStrict.edges n (actualTraceDiagramDegreeEquiv e n x) =
      actualTraceDiagramDegreeEquiv e (n+1) (delta R.asStrict.edges n x) := by
  funext s
  have hs : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos (n+1))
  change delta D.asStrict.edges n (actualTraceDiagramDegreeEquiv e n x) s =
    e s.val hs (delta R.asStrict.edges n x s)
  simp only [delta_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg (fun z : F s.val => sign s.val i.val • z)
  rw [D.original_delta_only_nonempty, R.original_delta_only_nonempty]
  have hi : (face s i).val.Nonempty := Finset.card_pos.mp (by rw [(face s i).property]; exact Nat.succ_pos n)
  exact read hi hs (Finset.erase_subset i.val s.val) (x (face s i))

#print axioms actualTraceDiagramDegreeEquiv
#print axioms actualTraceDiagramDegreeEquiv_delta
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
