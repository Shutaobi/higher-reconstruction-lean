import HigherReconstruction.DiagonalAngularFaceInterior

/-! Kontsevich §5.2.1 S1 keeps the new aerial marker. The resulting
quotient has (the nonsingular outside labels) plus that one label.
The printed n' + n'' = n − 1 in CF A.8 cannot have the required
dimension; the actual face has n' + n'' = n + 1. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
set_option maxHeartbeats 1300000

abbrev CFOriginalS1OuterLabels31 {n : ℕ} (A : Finset (Fin n)) :=
  {i : Fin n // i ∉ A} ⊕ Unit

theorem cfOriginalS1OuterLabels_card31 {n : ℕ} (A : Finset (Fin n)) :
    Fintype.card (CFOriginalS1OuterLabels31 A) = n-A.card+1 := by
  let e : {i : Fin n // i ∉ A} ≃ ↥(Aᶜ) :=
    { toFun := fun i => ⟨i.val,Finset.mem_compl.mpr i.property⟩
      invFun := fun i => ⟨i.val,Finset.mem_compl.mp i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Fintype.card ({i : Fin n // i ∉ A} ⊕ Unit) = n-A.card+1
  rw [Fintype.card_sum,Fintype.card_congr e,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_unit]

theorem cfOriginalS1FaceDimensions_marked31 {n m : ℕ} (A : Finset (Fin n)) (ha : 2≤A.card) :
    A.card + Fintype.card (CFOriginalS1OuterLabels31 A)=n+1 ∧
    (2*A.card-3)+(2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2)=2*n+m-3 := by
  rw [cfOriginalS1OuterLabels_card31]
  have hA : A.card≤n := by simpa using A.card_le_univ
  omega

theorem cfOriginalS1PrintedCount_incompatible31 {n m r s : ℕ}
    (hr : 2≤r) (hs : 2≤2*s+m) (hprinted : r+s=n-1) :
    (2*r-3)+(2*s+m-2) ≠ 2*n+m-3 := by omega

#print axioms cfOriginalS1OuterLabels_card31
#print axioms cfOriginalS1FaceDimensions_marked31
#print axioms cfOriginalS1PrintedCount_incompatible31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
