import HigherReconstruction.HRMarkedCFOriginalCodimWedgeOrderedMatrix31
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The same differentiated ordered graph determinant is also the
sum replacing the literal original column of the differentiated
edge. This is the coefficient used in the usual exterior formula. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 1500000

def cfOriginalCodimWedgeJetColumn31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (d : Chart K b m) (w : Fin G.arcs.card → Chart K b m)
    (i : Fin G.arcs.card) : Matrix (Fin G.arcs.card) (Fin G.arcs.card) K :=
  Matrix.of fun j k => if k=i then cfOriginalEdgeFirstJet31 x d (w j) (edges k).val.1 (edges k).val.2
    else form x (w j) (edges k).val.1 (edges k).val.2

theorem cfOriginalCodimWedgeJetColumn_product31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (d : Chart K b m) (w : Fin G.arcs.card → Chart K b m)
    (i : Fin G.arcs.card) (σ : Equiv.Perm (Fin G.arcs.card)) :
    (∏ j : Fin G.arcs.card, cfOriginalCodimWedgeJetColumn31 G x edges d w i (σ j) j) =
      cfOriginalEdgeFirstJet31 x d (w (σ i)) (edges i).val.1 (edges i).val.2 *
        ∏ j ∈ (Finset.univ : Finset (Fin G.arcs.card)).erase i,
          form x (w (σ j)) (edges j).val.1 (edges j).val.2 := by
  let f := fun j : Fin G.arcs.card => cfOriginalCodimWedgeJetColumn31 G x edges d w i (σ j) j
  have e₀ : f i = cfOriginalEdgeFirstJet31 x d (w (σ i)) (edges i).val.1 (edges i).val.2 := by
    simp [f,cfOriginalCodimWedgeJetColumn31]
  have e₁ : (∏ j ∈ (Finset.univ : Finset (Fin G.arcs.card)).erase i, f j) =
      ∏ j ∈ (Finset.univ : Finset (Fin G.arcs.card)).erase i, form x (w (σ j)) (edges j).val.1 (edges j).val.2 := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    simp [f,cfOriginalCodimWedgeJetColumn31,(Finset.mem_erase.mp hj).1]
  change (∏ j, f j) =
    cfOriginalEdgeFirstJet31 x d (w (σ i)) (edges i).val.1 (edges i).val.2 *
      ∏ j ∈ (Finset.univ : Finset (Fin G.arcs.card)).erase i, form x (w (σ j)) (edges j).val.1 (edges j).val.2
  rw [← e₀,← e₁]
  exact (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm

theorem cfOriginalCodimWedgeJet_asColumnDetSum31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (d : Chart K b m) (w : Fin G.arcs.card → Chart K b m) :
    cfOriginalCodimWedgeJet31 G x edges d w =
      ∑ i : Fin G.arcs.card, (cfOriginalCodimWedgeJetColumn31 G x edges d w i).det := by
  unfold cfOriginalCodimWedgeJet31
  simp_rw [Finset.mul_sum,Matrix.det_apply']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  rw [cfOriginalCodimWedgeJetColumn_product31]

#print axioms cfOriginalCodimWedgeJetColumn_product31
#print axioms cfOriginalCodimWedgeJet_asColumnDetSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
