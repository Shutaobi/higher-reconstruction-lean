import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidLeafSeparation31

/-! Children of the literal canonical collision tree are the equality
fibres in the actual retained ellipsoid factor. Their underlying sets
are the original doubled labels. Every child is proper, because the
actual factor has mean zero and second moment one. No choice of tree
partition is added as a premise. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWCollisionChild31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (i : ↥B.val) : Finset (CFDoubleLabels31 b n) := by
  classical
  exact B.val.filter (fun j => ∃ hj : j ∈ B.val, (w B).val ⟨j,hj⟩ = (w B).val i)

theorem cf31ARRTWCollisionChild_mem31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (i j : ↥B.val) :
    j.val ∈ cf31ARRTWCollisionChild31 w B i ↔ (w B).val j = (w B).val i := by
  classical
  unfold cf31ARRTWCollisionChild31
  constructor
  · intro h
    obtain ⟨_,hj,e⟩ := Finset.mem_filter.mp h
    exact e
  · intro h
    exact Finset.mem_filter.mpr ⟨j.property,j.property,h⟩

theorem cf31ARRTWCollisionChild_ssubset31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (i : ↥B.val) :
    cf31ARRTWCollisionChild31 w B i ⊂ B.val := by
  classical
  apply ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro e
  obtain ⟨j,hj⟩ := cf31ARRTWEllipsoid_leafSeparation31 (w B) i
  exact hj ((cf31ARRTWCollisionChild_mem31 w B i j).mp (e.symm ▸ j.property))

theorem cf31ARRTWCollisionChild_disjoint31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (i j : ↥B.val)
    (hne : (w B).val i ≠ (w B).val j) :
    Disjoint (cf31ARRTWCollisionChild31 w B i) (cf31ARRTWCollisionChild31 w B j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro k hki hkj
  have hk : k ∈ B.val := (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w B i)).1 hki
  exact hne (((cf31ARRTWCollisionChild_mem31 w B i ⟨k,hk⟩).mp hki).symm.trans
    ((cf31ARRTWCollisionChild_mem31 w B j ⟨k,hk⟩).mp hkj))

theorem cf31ARRTWCollisionChild_congr31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (i j : ↥B.val) (h : (w B).val i = (w B).val j) :
    cf31ARRTWCollisionChild31 w B i = cf31ARRTWCollisionChild31 w B j := by
  classical
  unfold cf31ARRTWCollisionChild31
  ext k
  simp only [Finset.mem_filter,h]

#print axioms cf31ARRTWCollisionChild_mem31
#print axioms cf31ARRTWCollisionChild_ssubset31
#print axioms cf31ARRTWCollisionChild_disjoint31
#print axioms cf31ARRTWCollisionChild_congr31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
