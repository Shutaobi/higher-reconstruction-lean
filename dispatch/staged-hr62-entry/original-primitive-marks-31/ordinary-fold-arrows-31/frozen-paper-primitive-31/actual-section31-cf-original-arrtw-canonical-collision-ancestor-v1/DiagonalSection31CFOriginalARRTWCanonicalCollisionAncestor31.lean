import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionChild31
import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Find

/-! Canonical finite ancestry at a literal product point. The node
relation uses actual retained children in that point's own factors.
A least-cardinality ancestor containing a retained subset has two
separated members of that subset. Positivity is therefore a real
consequence, not an independent least-ancestor hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWCollidesInto31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B C : CF31ARRTWRetainedSubset31 b n) : Prop :=
  ∃ i : ↥B.val, C.val = cf31ARRTWCollisionChild31 w B i

theorem cf31ARRTWCollidesInto_card_lt31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B C : CF31ARRTWRetainedSubset31 b n) (he : cf31ARRTWCollidesInto31 w B C) :
    C.val.card < B.val.card := by
  obtain ⟨i,hi⟩ := he
  rw [hi]
  exact Finset.card_lt_card (cf31ARRTWCollisionChild_ssubset31 w B i)

theorem cf31ARRTWCanonicalCollisionAncestor31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (R S : CF31ARRTWRetainedSubset31 b n) (hSR : S.val ⊆ R.val) :
    ∃ B : CF31ARRTWRetainedSubset31 b n, Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R B ∧
      ∃ hSB : S.val ⊆ B.val, ∃ i j : ↥S.val,
        (w B).val ⟨i.val,hSB i.property⟩ ≠ (w B).val ⟨j.val,hSB j.property⟩ := by
  classical
  let P (m : ℕ) := ∃ B : CF31ARRTWRetainedSubset31 b n,
    Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R B ∧ S.val ⊆ B.val ∧ B.val.card = m
  have ex : ∃ m, P m := ⟨R.val.card,R,Relation.ReflTransGen.refl,hSR,rfl⟩
  obtain ⟨B,hRB,hSB,hmin⟩ := Nat.find_spec ex
  refine ⟨B,hRB,hSB,?_⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  let ii : ↥B.val := ⟨i,hSB hi⟩
  by_contra! he
  let C := cf31ARRTWCollisionChild31 w B ii
  have hSC : S.val ⊆ C := by
    intro j hj
    exact (cf31ARRTWCollisionChild_mem31 w B ii ⟨j,hSB hj⟩).mpr (he ⟨j,hj⟩ ⟨i,hi⟩)
  let D : CF31ARRTWRetainedSubset31 b n := ⟨C,S.property.trans_le (Finset.card_le_card hSC)⟩
  have step : cf31ARRTWCollidesInto31 w B D := ⟨ii,rfl⟩
  have hD : Nat.find ex ≤ D.val.card := Nat.find_min' ex ⟨D,hRB.tail step,hSC,rfl⟩
  have hlt : D.val.card < B.val.card := cf31ARRTWCollidesInto_card_lt31 w B D step
  exact (not_lt_of_ge hD) (hmin ▸ hlt)

#print axioms cf31ARRTWCollidesInto_card_lt31
#print axioms cf31ARRTWCanonicalCollisionAncestor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
