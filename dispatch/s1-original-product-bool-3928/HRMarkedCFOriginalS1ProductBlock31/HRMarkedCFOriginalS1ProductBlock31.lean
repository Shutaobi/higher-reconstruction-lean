import HigherReconstruction.HRMarkedCFOriginalS1DegreeFilter31

/-! Signed product splitting for the very same S1 boundary matrix,
with a separate ordered row-to-factor map and actual tangent columns.
The mixed blocks vanish by the verified original edge restrictions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
  (P : ↥A → K × K) (Q : CFOriginalS1OutsideVertex31 A m → K × K)
  (dP : Fin (2*A.card-3) → ↥A → K × K)
  (dQ : Fin (2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2) →
    CFOriginalS1OutsideVertex31 A m → K × K)
  (rows axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 A m)
set_option maxHeartbeats 1550000

def cfOriginalS1BoundaryInnerMatrix31 :
    Matrix (Fin (2*A.card-3)) (Fin (2*A.card-3)) K :=
  (cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes).submatrix
    (fun i => rows.symm (.inl i)) (fun j => axes.symm (.inl j))

def cfOriginalS1BoundaryOuterMatrix31 :
    Matrix (Fin (2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2))
      (Fin (2*Fintype.card (CFOriginalS1OuterLabels31 A)+m-2)) K :=
  (cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes).submatrix
    (fun i => rows.symm (.inr i)) (fun j => axes.symm (.inr j))

theorem cfOriginalS1BoundaryMatrix_blocks31
    (hrow : ∀ e : ↥G.arcs, decide (e.val.1 ∈ A ∧ inside A ∅ e.val.2) =
      cfOriginalS1AxisInner31 A (rows e)) :
    (cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes).submatrix rows.symm axes.symm =
      Matrix.fromBlocks (cfOriginalS1BoundaryInnerMatrix31 A G P Q dP dQ rows axes) 0 0
        (cfOriginalS1BoundaryOuterMatrix31 A G P Q dP dQ rows axes) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · change cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes (rows.symm (.inl i)) (axes.symm (.inr j)) = 0
    apply cfOriginalS1BoundaryMatrix_separated31
    rw [hrow,rows.apply_symm_apply,axes.apply_symm_apply]
    exact (show true ≠ false by decide)
  · change cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes (rows.symm (.inr i)) (axes.symm (.inl j)) = 0
    apply cfOriginalS1BoundaryMatrix_separated31
    rw [hrow,rows.apply_symm_apply,axes.apply_symm_apply]
    exact Bool.false_ne_true
  · rfl

theorem cfOriginalS1BoundaryMatrix_factor31
    (hrow : ∀ e : ↥G.arcs, decide (e.val.1 ∈ A ∧ inside A ∅ e.val.2) =
      cfOriginalS1AxisInner31 A (rows e)) :
    (cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes).det =
      (Equiv.Perm.sign (axes.symm.trans rows) : ℤ) *
        ((cfOriginalS1BoundaryInnerMatrix31 A G P Q dP dQ rows axes).det *
          (cfOriginalS1BoundaryOuterMatrix31 A G P Q dP dQ rows axes).det) := by
  let M := cfOriginalS1BoundaryMatrix31 A G P Q dP dQ axes
  have hm : M.submatrix axes.symm axes.symm =
      (M.submatrix rows.symm axes.symm).submatrix (axes.symm.trans rows) id := by
    ext i j
    simp only [Matrix.submatrix_apply,Equiv.trans_apply,Equiv.symm_apply_apply,id_eq]
  have he := congrArg Matrix.det hm
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_permute] at he
  change M.det = _ * (M.submatrix rows.symm axes.symm).det at he
  rw [show M.submatrix rows.symm axes.symm = _ from
      cfOriginalS1BoundaryMatrix_blocks31 A G P Q dP dQ rows axes hrow,
    Matrix.det_fromBlocks_zero₁₂] at he
  exact he

#print axioms cfOriginalS1BoundaryMatrix_blocks31
#print axioms cfOriginalS1BoundaryMatrix_factor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
