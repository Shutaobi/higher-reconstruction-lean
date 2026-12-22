import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionChild31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureConjugate31

/-! The actual canonical child classes transform under the original
doubled-label conjugation. Equality at a real center makes the child
invariant; inequality gives a distinct disjoint reflected branch.
The original arc direction and label order are not changed here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31ARRTWOriginalBar_injective31 :
    Function.Injective (bar : ℝ × ℝ → ℝ × ℝ) := by
  intro p q h
  apply Prod.ext
  · have hp : (bar p).1 = (bar q).1 := congrArg (fun v : ℝ × ℝ => v.1) h
    exact hp
  · have e : -p.2 = -q.2 := congrArg Prod.snd h
    exact neg_injective e

theorem cf31ARRTWCollisionChild_mapConjugate31
    (B : CF31ARRTWRetainedSubset31 b n) (i : ↥B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    let T := cf31ARRTWRetainedImage31 f B
    (cf31ARRTWCollisionChild31 w B i).map f =
      cf31ARRTWCollisionChild31 w T ⟨f i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩ := by
  classical
  intro f T
  let i' : ↥T.val := ⟨f i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  have read (j : ↥B.val) :
      (w T).val ⟨f j.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩ = bar ((w B).val j) :=
    cf31ARRTWEllipsoidClosure_conjugate31 B j w hw
  ext k
  constructor
  · intro hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
    have hB : j ∈ B.val :=
      (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w B i)).1 hj
    let J : ↥B.val := ⟨j,hB⟩
    let J' : ↥T.val := ⟨f j,Finset.mem_map.mpr ⟨j,hB,rfl⟩⟩
    apply (cf31ARRTWCollisionChild_mem31 w T i' J').mpr
    exact (read J).trans ((congrArg bar ((cf31ARRTWCollisionChild_mem31 w B i J).mp hj)).trans (read i).symm)
  · intro hm
    have hk : k ∈ T.val :=
      (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w T i')).1 hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (show k ∈ B.val.map f from hk)
    let J : ↥B.val := ⟨j,hj⟩
    let J' : ↥T.val := ⟨f j,Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩
    have e := (cf31ARRTWCollisionChild_mem31 w T i' J').mp hm
    have e' : bar ((w B).val J) = bar ((w B).val i) := (read J).symm.trans (e.trans (read i))
    exact Finset.mem_map.mpr ⟨j,(cf31ARRTWCollisionChild_mem31 w B i J).mpr
      (cf31ARRTWOriginalBar_injective31 e'),rfl⟩

#print axioms cf31ARRTWCollisionChild_mapConjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
