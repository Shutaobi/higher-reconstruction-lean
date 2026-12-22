import HigherReconstruction.HRMarkedCFOriginalEdgeJet31
import HigherReconstruction.DiagonalAngularFaceCensus

/-! Literal original ordered codimension graph determinant, and its
explicit signed coefficient obtained by differentiating one actual
edge in the product. Direction rows / edge columns match the
permutation convention of Matrix.det_apply and the original
exterior-jet alternator. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 1350000

def cfOriginalCodimWedgeMatrix31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (w : Fin G.arcs.card → Chart K b m) :
    Matrix (Fin G.arcs.card) (Fin G.arcs.card) K :=
  Matrix.of fun j i => form x (w j) (edges i).val.1 (edges i).val.2

theorem cfOriginalCodimWedgeDet_apply31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (w : Fin G.arcs.card → Chart K b m) :
    (cfOriginalCodimWedgeMatrix31 G x edges w).det =
      ∑ σ : Equiv.Perm (Fin G.arcs.card), ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ i : Fin G.arcs.card, form x (w (σ i)) (edges i).val.1 (edges i).val.2 := by
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  change ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin G.arcs.card,
      form x (w (σ i)) (edges i).val.1 (edges i).val.2) = _
  rw [zsmul_eq_mul]

def cfOriginalCodimWedgeJet31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (d : Chart K b m) (w : Fin G.arcs.card → Chart K b m) : K :=
  ∑ σ : Equiv.Perm (Fin G.arcs.card), ((Equiv.Perm.sign σ : ℤ) : K) *
    ∑ i : Fin G.arcs.card,
      cfOriginalEdgeFirstJet31 x d (w (σ i)) (edges i).val.1 (edges i).val.2 *
        ∏ j ∈ (Finset.univ : Finset (Fin G.arcs.card)).erase i,
          form x (w (σ j)) (edges j).val.1 (edges j).val.2

#print axioms cfOriginalCodimWedgeDet_apply31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
