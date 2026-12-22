import HigherReconstruction.HRMarkedCFActualRankInversionBilinear31

/-! Read the already used ordered-vertex inversion counter as the
literal unordered vertex pair sum filtered by the concrete rank. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1450000

theorem cfActualOrderSum_rank31 (q : V → V → ℤ) (rank : V → ℕ) (l : List V)
    (h : l.Pairwise (fun a b => rank a < rank b)) (hn : l.Nodup) :
    orderSum q l =
      ∑ u ∈ l.toFinset, ∑ v ∈ l.toFinset, if rank v < rank u then q u v else 0 := by
  induction l with
  | nil => simp [orderSum]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp h
    have notA : a ∉ l.toFinset := fun v => ha (List.mem_toFinset.mp v)
    have hzero : (∑ v ∈ insert a l.toFinset, if rank v < rank a then q a v else 0) = 0 := by
      rw [Finset.sum_insert notA,if_neg (lt_irrefl _),zero_add]
      apply Finset.sum_eq_zero
      intro v hv
      exact if_neg (not_lt.mpr (hb v (List.mem_toFinset.mp hv)).le)
    rw [orderSum,← List.sum_toFinset _ hl,ih hs hl,List.toFinset_cons,Finset.sum_insert notA,hzero,zero_add,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_insert notA,if_pos (hb v (List.mem_toFinset.mp hv))]

theorem cfActualRankInvBilinear_readsVertexInv31 {b m : ℕ} (l : List (Vertex b m))
    (rank : Vertex b m → ℕ) (d : Vertex b m → ℤ)
    (hs : l.Pairwise (fun a b => rank a < rank b)) (hn : l.Nodup)
    (hall : l.toFinset = Finset.univ) :
    cfActualVertexInv31 d l = cfActualRankInvBilinear31 address rank d d := by
  rw [cfActualVertexInv31,cfActualOrderSum_rank31 _ rank l hs hn,hall]
  unfold cfActualRankInvBilinear31
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : rank b < rank a <;> by_cases h' : address a < address b <;>
    simp [cfActualVertexInvPair31,cfActualRankInvPair31,h,h']

omit [DecidableEq V] in
theorem cfActualRankInvBilinear_same31 [Fintype V] (rank : V → ℕ) (d : V → ℤ) :
    cfActualRankInvBilinear31 rank rank d d = 0 := by
  have H (a b : V) : cfActualRankInvPair31 rank rank a b = 0 := by
    apply if_neg
    intro e
    exact (not_lt_of_ge e.1.le) e.2
  simp [cfActualRankInvBilinear31,H]

#print axioms cfActualOrderSum_rank31
#print axioms cfActualRankInvBilinear_readsVertexInv31
#print axioms cfActualRankInvBilinear_same31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
