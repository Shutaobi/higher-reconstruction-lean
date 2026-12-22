import HigherReconstruction.HRMarkedCFOriginalCodimWedgeJetAugmented31
import HigherReconstruction.HRMarkedCFCodimOpenClosure31
import Mathlib.Algebra.BigOperators.Fin

/-! The omitted-direction exterior derivative of the actual original
wedge is exactly the already-checked original alternating edge jet.
Do not substitute a different closed form: both expressions are
the same original determinants, graph edges, and sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 1700000

theorem cfOriginalCodimJetAugmented_perm31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m)
    (q : Fin (G.arcs.card+1)) (i : Fin G.arcs.card) :
    (cfOriginalCodimJetAugmented31 G x edges v q i).det =
      ∑ σ : Equiv.Perm (Fin (G.arcs.card+1)), if σ 0=q then
        cfExteriorRowTerm31
          (fun j ℓ => form x (v ℓ) (edges j).val.1 (edges j).val.2)
          (fun j ℓ => cfOriginalEdgeFirstJet31 x (v j) (v ℓ) (edges i).val.1 (edges i).val.2) i σ
        else 0 := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ,cfOriginalCodimJetAugmented_zeroCol31]
  by_cases e : σ 0=q
  · simp only [if_pos e,one_mul]
    let f (j : Fin G.arcs.card) := cfOriginalCodimJetAugmented31 G x edges v q i (σ j.succ) j.succ
    have e₀ : f i = cfOriginalEdgeFirstJet31 x (v q) (v (σ i.succ)) (edges i).val.1 (edges i).val.2 := by
      change (if i=i then cfOriginalEdgeFirstJet31 x (v q) (v (σ i.succ)) (edges i).val.1 (edges i).val.2
        else form x (v (σ i.succ)) (edges i).val.1 (edges i).val.2) = _
      rw [if_pos rfl]
    have ep : (∏ j ∈ (Finset.univ : Finset (Fin G.arcs.card)).erase i, f j) =
        ∏ j ∈ (Finset.univ : Finset (Fin G.arcs.card)).erase i,
          form x (v (σ j.succ)) (edges j).val.1 (edges j).val.2 := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      change (if j=i then cfOriginalEdgeFirstJet31 x (v q) (v (σ j.succ)) (edges j).val.1 (edges j).val.2
        else form x (v (σ j.succ)) (edges j).val.1 (edges j).val.2) = _
      rw [if_neg (Finset.mem_erase.mp hj).1]
    change ((Equiv.Perm.sign σ : ℤ) : K) * (∏ j, f j) = _
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),e₀,ep,cfExteriorRowTerm31,e]
    ring
  · simp only [if_neg e,zero_mul,mul_zero]

def cfOriginalCodimWedgeExteriorByOmission31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m) : K :=
  ∑ q : Fin (G.arcs.card+1), (-1:K)^q.val *
    cfOriginalCodimWedgeJet31 G x edges (v q) (fun j => v (q.succAbove j))

theorem cfOriginalCodimWedgeExteriorByOmission_eq31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m) :
    cfOriginalCodimWedgeExteriorByOmission31 G x edges v = cfOriginalCodimLocalExterior31 G x edges v := by
  unfold cfOriginalCodimWedgeExteriorByOmission31 cfOriginalCodimLocalExterior31
  simp_rw [cfOriginalCodimWedgeJet_asColumnDetSum31,Finset.mul_sum,← cfOriginalCodimJetAugmented_laplace31,
    cfOriginalCodimJetAugmented_perm31]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp

theorem cfOriginalCodimWedgeExteriorByOmission_zero31 [CharZero K] (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m) :
    cfOriginalCodimWedgeExteriorByOmission31 G x edges v = 0 :=
  (cfOriginalCodimWedgeExteriorByOmission_eq31 G x edges v).trans
    (cfOriginalCodimLocalExterior_zero31 G x edges v)

#print axioms cfOriginalCodimJetAugmented_perm31
#print axioms cfOriginalCodimWedgeExteriorByOmission_eq31
#print axioms cfOriginalCodimWedgeExteriorByOmission_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
