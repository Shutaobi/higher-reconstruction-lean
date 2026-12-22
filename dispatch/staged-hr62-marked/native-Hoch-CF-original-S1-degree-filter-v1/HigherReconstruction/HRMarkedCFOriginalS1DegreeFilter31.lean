import HigherReconstruction.HRMarkedCFOriginalS1BoundaryMatrix31

/-! The physical S1 matrix has exactly 2r−3 true planar tangent
columns. Thus any original arc count with a different number of
inside edges forces determinant zero before invoking §6.6. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1450000

theorem cfOriginalS1AxisInner_count31 (axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 A m) :
    Fintype.card {j : ↥G.arcs // cfOriginalS1AxisInner31 A (axes j) = true} = 2*A.card-3 := by
  let T := {j : ↥G.arcs // cfOriginalS1AxisInner31 A (axes j) = true}
  have h (j : T) : ∃ i : Fin (2*A.card-3), axes j.val = .inl i := by
    cases e : axes j.val with
    | inl i => exact ⟨i,rfl⟩
    | inr i =>
      have he := j.property
      rw [e] at he
      contradiction
  let k (i : Fin (2*A.card-3)) : T := ⟨axes.symm (.inl i),by rw [Equiv.apply_symm_apply]; rfl⟩
  let e : T ≃ Fin (2*A.card-3) :=
    { toFun := fun j => Classical.choose (h j)
      invFun := k
      left_inv := by
        intro j
        apply Subtype.ext
        change axes.symm (.inl (Classical.choose (h j))) = j.val
        rw [← Classical.choose_spec (h j),Equiv.symm_apply_apply]
      right_inv := by
        intro i
        have he := Classical.choose_spec (h (k i))
        change axes (axes.symm (.inl i)) = .inl (Classical.choose (h (k i))) at he
        have hsame : (Sum.inl i : CFOriginalS1ProductAxes31 A m) = .inl (Classical.choose (h (k i))) :=
          (axes.apply_symm_apply (Sum.inl i)).symm.trans he
        exact (Sum.inl.inj hsame).symm }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem cfOriginalS1BoundaryMatrix_degreeZero31 (axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 A m)
    (P : ↥A → K × K) (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dP : Fin (2*A.card-3) → ↥A → K × K)
    (dQ : Fin (2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2) → CFOriginalS1OutsideVertex31 A m → K × K)
    (h : (internal G A ∅).card ≠ 2*A.card-3) :
    (cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes).det = 0 := by
  apply actual_degree_vanish G A ∅ _ (fun j => cfOriginalS1AxisInner31 A (axes j)) _
    (cfOriginalS1BoundaryMatrix_separated31 A G P Q dP dQ axes)
  rw [cfOriginalS1AxisInner_count31 A G axes]
  exact h

#print axioms cfOriginalS1AxisInner_count31
#print axioms cfOriginalS1BoundaryMatrix_degreeZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
