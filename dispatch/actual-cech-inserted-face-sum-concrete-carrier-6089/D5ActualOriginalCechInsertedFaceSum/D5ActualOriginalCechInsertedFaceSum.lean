import HigherReconstruction.D5GeoCechRestrictions

/-! The ordered Čech face-family of an inserted support splits
literally into the anchor and the faces indexed by the old support.
This is a finite sum identity, separate from reindexing coefficient
sections or from any Čech homotopy. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe v

def nativeD5OriginalCechInsertFaceAnchor
    (s : Finset (Fin 6)) (a : Fin 6) : Face (insert a s) :=
  ⟨a, Finset.mem_insert_self _ _⟩

def nativeD5OriginalCechInsertFaceEmbedding
    (s : Finset (Fin 6)) (a : Fin 6) : Face s ↪ Face (insert a s) where
  toFun b := ⟨b.val, Finset.mem_insert.mpr (Or.inr b.property)⟩
  inj' := by
    intro b c e
    apply Subtype.ext
    exact congrArg (fun i : Face (insert a s) => i.val) e

theorem nativeD5OriginalCechInsertedFace_sum {M : Type v} [AddCommMonoid M]
    (s : Finset (Fin 6)) (a : Fin 6) (ha : a ∉ s) (g : Face (insert a s) → M) :
    (∑ i : Face (insert a s), g i) = g (nativeD5OriginalCechInsertFaceAnchor s a) +
      ∑ b : Face s, g (nativeD5OriginalCechInsertFaceEmbedding s a b) := by
  classical
  let ia := nativeD5OriginalCechInsertFaceAnchor s a
  let e := nativeD5OriginalCechInsertFaceEmbedding s a
  have disjoint : ia ∉ (Finset.univ : Finset (Face s)).map e := by
    intro h
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h
    have eq : b.val = a := congrArg Subtype.val hb
    exact ha (eq ▸ b.property)
  have exhaust :
      (Finset.univ : Finset (Face (insert a s))) = insert ia ((Finset.univ : Finset (Face s)).map e) := by
    apply Finset.ext
    intro i
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    rcases Finset.mem_insert.mp i.property with hi | hi
    · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hi))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr
        ⟨⟨i.val, hi⟩, Finset.mem_univ _, Subtype.ext rfl⟩))
  rw [exhaust, Finset.sum_insert disjoint, Finset.sum_map]

#print axioms nativeD5OriginalCechInsertFaceAnchor
#print axioms nativeD5OriginalCechInsertFaceEmbedding
#print axioms nativeD5OriginalCechInsertedFace_sum
end HigherReconstruction.D5ActualAffine
end
