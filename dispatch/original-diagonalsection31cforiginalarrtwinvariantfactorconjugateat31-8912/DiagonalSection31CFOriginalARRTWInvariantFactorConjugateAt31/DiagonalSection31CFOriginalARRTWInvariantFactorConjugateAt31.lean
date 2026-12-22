import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureConjugate31

/-! Same-factor conjugation for a genuine reflection-invariant
retained parent. Both coordinates are read in that exact canonical
factor; the subtype transport does not change any original label. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWInvariantFactor_conjugateAt31
    (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i : ↥B.val) :
    ∃ h : cf31ARRTWDoubledConjugate31 b n i.val ∈ B.val,
      (w B).val ⟨cf31ARRTWDoubledConjugate31 b n i.val,h⟩ = bar ((w B).val i) := by
  let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  let T := cf31ARRTWRetainedImage31 f B
  have e : T = B := Subtype.ext hB
  have hT : f i.val ∈ T.val := Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩
  have h : f i.val ∈ B.val := by
    change f i.val ∈ B.val.map f at hT
    exact (congrArg (fun A : Finset (CFDoubleLabels31 b n) => f i.val ∈ A) hB).mp hT
  have read (X Y : CF31ARRTWRetainedSubset31 b n) (e : X = Y)
      (j : CFDoubleLabels31 b n) (hx : j ∈ X.val) (hy : j ∈ Y.val) :
      (w X).val ⟨j,hx⟩ = (w Y).val ⟨j,hy⟩ := by
    subst Y
    rfl
  exact ⟨h,(read T B e _ hT h).symm.trans (cf31ARRTWEllipsoidClosure_conjugate31 B i w hw)⟩

#print axioms cf31ARRTWInvariantFactor_conjugateAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
