import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31
import HigherReconstruction.PeifferNodeOrigin

/-! The actual cone-origin ideal on the two original blow-up charts.
These are the local ideals used before taking the closed fibre; this
does not identify that fibre or change either chart. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private theorem nodeOriginSpanReduce31 {A : Type*} [CommRing A]
    (s y z w r : A) (hw : y * r = w) (hz : w * r = z) :
    Ideal.span ({s, y, z, w} : Set A) = Ideal.span ({s, y} : Set A) := by
  let I : Ideal A := Ideal.span ({s, y} : Set A)
  have hs : s ∈ I := Ideal.subset_span (by simp)
  have hy : y ∈ I := Ideal.subset_span (by simp)
  have hwI : w ∈ I := by
    rw [←hw, mul_comm y r]
    exact I.mul_mem_left r hy
  have hzI : z ∈ I := by
    rw [←hz, mul_comm w r]
    exact I.mul_mem_left r hwI
  apply le_antisymm
  · apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hs, hy, hzI, hwI⟩
  · apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem nodeOriginSwapPair31 {A : Type*} (s y z w : A) :
    ({s, y, z, w} : Set A) = {s, z, y, w} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

theorem literalNodeOriginImageU31 :
    (origin k).map (algebraMap (cone k) (chartU k)) =
      Ideal.span ({algebraMap (cone k) (chartU k) (cS k),
        algebraMap (cone k) (chartU k) (cU k)} : Set (chartU k)) := by
  let f : cone k →+* chartU k := algebraMap (cone k) (chartU k)
  change Ideal.map f (origin k) = Ideal.span ({f (cS k), f (cU k)} : Set (chartU k))
  rw [origin, Ideal.map_span]
  simp only [Set.image_insert, Set.image_singleton]
  exact nodeOriginSpanReduce31 (f (cS k)) (f (cU k)) (f (cV k)) (f (cW k))
    (literalNodeTInU31 k) (Subtype.ext (UT k)) (Subtype.ext (WT k))

theorem literalNodeOriginImageW31 :
    (origin k).map (algebraMap (cone k) (chartW k)) =
      Ideal.span ({algebraMap (cone k) (chartW k) (cS k),
        algebraMap (cone k) (chartW k) (cV k)} : Set (chartW k)) := by
  let f : cone k →+* chartW k := algebraMap (cone k) (chartW k)
  change Ideal.map f (origin k) = Ideal.span ({f (cS k), f (cV k)} : Set (chartW k))
  rw [origin, Ideal.map_span]
  simp only [Set.image_insert, Set.image_singleton]
  exact (congrArg (fun q : Set (chartW k) => Ideal.span q)
    (nodeOriginSwapPair31 (f (cS k)) (f (cU k)) (f (cV k)) (f (cW k)))).trans
      (nodeOriginSpanReduce31 (f (cS k)) (f (cV k)) (f (cU k)) (f (cW k))
        (literalNodeJInW31 k) (Subtype.ext (VJ k)) (Subtype.ext (WJ k)))

#print axioms literalNodeOriginImageU31
#print axioms literalNodeOriginImageW31
end HigherReconstruction.ResidueDual.Node.Cech
end
