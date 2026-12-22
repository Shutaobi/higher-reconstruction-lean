import HigherReconstruction.HRMarkedCFOriginalCodimWedgeJetColumns31

/-! The actual omitted-direction derivative minor is the Laplace
minor of an augmented same-edge matrix. Column zero singles out
the differentiated input, so the cofactor has exactly its sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 1400000

def cfOriginalCodimJetAugmented31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m)
    (q : Fin (G.arcs.card+1)) (i : Fin G.arcs.card) :
    Matrix (Fin (G.arcs.card+1)) (Fin (G.arcs.card+1)) K :=
  Matrix.of fun j k => Fin.cases (if j=q then 1 else 0)
    (fun k => if k=i then cfOriginalEdgeFirstJet31 x (v q) (v j) (edges k).val.1 (edges k).val.2
      else form x (v j) (edges k).val.1 (edges k).val.2) k

theorem cfOriginalCodimJetAugmented_zeroCol31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m)
    (q j : Fin (G.arcs.card+1)) (i : Fin G.arcs.card) :
    cfOriginalCodimJetAugmented31 G x edges v q i j 0 = if j=q then 1 else 0 := rfl

theorem cfOriginalCodimJetAugmented_minor31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m)
    (q : Fin (G.arcs.card+1)) (i : Fin G.arcs.card) :
    (cfOriginalCodimJetAugmented31 G x edges v q i).submatrix q.succAbove Fin.succ =
      cfOriginalCodimWedgeJetColumn31 G x edges (v q) (fun j => v (q.succAbove j)) i := by
  apply Matrix.ext
  intro j k
  rfl

theorem cfOriginalCodimJetAugmented_laplace31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m)
    (q : Fin (G.arcs.card+1)) (i : Fin G.arcs.card) :
    (cfOriginalCodimJetAugmented31 G x edges v q i).det =
      (-1:K)^q.val * (cfOriginalCodimWedgeJetColumn31 G x edges (v q) (fun j => v (q.succAbove j)) i).det := by
  rw [Matrix.det_succ_column_zero,Finset.sum_eq_single q]
  · rw [cfOriginalCodimJetAugmented_zeroCol31,if_pos rfl,mul_one,cfOriginalCodimJetAugmented_minor31]
  · intro j _ hne
    rw [cfOriginalCodimJetAugmented_zeroCol31,if_neg hne,mul_zero,zero_mul]
  · intro hq
    exact (hq (Finset.mem_univ _)).elim

#print axioms cfOriginalCodimJetAugmented_minor31
#print axioms cfOriginalCodimJetAugmented_laplace31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
