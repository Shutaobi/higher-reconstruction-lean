import D5ActualOriginalCechDegreeZeroAbsentIndex

/-! The literal two faces encountered at degree zero when the anchor
is absent. This records the precise singleton destinations and the
existing ordered signs; it makes no cohomological assertion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe v

def nativeD5OriginalCechDegreeZeroAbsent_anchorFace
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∉ s.val) :
    Face (nativeD5OriginalCechAnchorInsertIndex a s ha).val :=
  ⟨a, Finset.mem_insert_self _ _⟩

def nativeD5OriginalCechDegreeZeroAbsent_otherFace
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∉ s.val) (b : Face s.val) :
    Face (nativeD5OriginalCechAnchorInsertIndex a s ha).val :=
  ⟨b.val, Finset.mem_insert.mpr (Or.inr b.property)⟩

theorem nativeD5OriginalCechDegreeZeroAbsent_anchorFaceIndex
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∉ s.val) :
    face (nativeD5OriginalCechAnchorInsertIndex a s ha)
      (nativeD5OriginalCechDegreeZeroAbsent_anchorFace s a ha) = s := by
  apply Subtype.ext
  change (insert a s.val).erase a = s.val
  ext j
  by_cases hj : j = a
  · subst j
    simp [ha]
  · simp [Finset.mem_erase, hj]

theorem nativeD5OriginalCechDegreeZeroAbsent_pair_sum
    {M : Type v} [AddCommMonoid M]
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∉ s.val) (b : Face s.val)
    (g : Face (nativeD5OriginalCechAnchorInsertIndex a s ha).val → M) :
    (∑ i, g i) = g (nativeD5OriginalCechDegreeZeroAbsent_anchorFace s a ha) +
      g (nativeD5OriginalCechDegreeZeroAbsent_otherFace s a ha b) := by
  classical
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let ia := nativeD5OriginalCechDegreeZeroAbsent_anchorFace s a ha
  let ib := nativeD5OriginalCechDegreeZeroAbsent_otherFace s a ha b
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show s.val.card = 1 from s.property)
  have bj : b.val = j := Finset.mem_singleton.mp (hj ▸ b.property)
  have hb : s.val = {b.val} := hj.trans (congrArg (fun k : Fin 6 => ({k} : Finset (Fin 6))) bj.symm)
  have hne : ia ≠ ib := by
    intro e
    have same : a = b.val := congrArg Subtype.val e
    exact ha (same.symm ▸ b.property)
  have cover (i : Face t.val) : i = ia ∨ i = ib := by
    rcases Finset.mem_insert.mp i.property with hi | hi
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp (hb ▸ hi)))
  have all : (Finset.univ : Finset (Face t.val)) = {ia, ib} := by
    ext i
    rcases cover i with hi | hi
    · simp [hi]
    · simp [hi]
  rw [all, Finset.sum_pair hne]

theorem nativeD5OriginalCechDegreeZeroAbsent_signPair
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∉ s.val) (b : Face s.val) :
    let t := nativeD5OriginalCechAnchorInsertIndex a s ha
    sign t.val a + sign t.val b.val = 0 :=
  (nativeD5OriginalCechDegreeZeroAbsent_pair_sum s a ha b (fun i =>
      sign (nativeD5OriginalCechAnchorInsertIndex a s ha).val i.val)).symm.trans
    (twoSigns (nativeD5OriginalCechAnchorInsertIndex a s ha))

#print axioms nativeD5OriginalCechDegreeZeroAbsent_anchorFaceIndex
#print axioms nativeD5OriginalCechDegreeZeroAbsent_pair_sum
#print axioms nativeD5OriginalCechDegreeZeroAbsent_signPair
end HigherReconstruction.D5ActualAffine
end
