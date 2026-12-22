import HigherReconstruction.HRMarkedCFActualVertexProductReorder31

/-! Graded transport across the *same* finite vertex set in two orders.
A degree debit at one vertex changes the order-change phase by the
row and column of its true crossing pairs. It will be applied to the
two actual target/source debits of the parent tau. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical
variable {V : Type} [Fintype V]

def cfActualRankInvPair31 (a b : V → ℕ) (v w : V) : ℤ :=
  if a v < a w ∧ b w < b v then 1 else 0

def cfActualRankInvBilinear31 (a b : V → ℕ) (d e : V → ℤ) : ℤ :=
  ∑ v, d v * ∑ w, cfActualRankInvPair31 a b v w * e w

def cfActualRankDebit31 (d : V → ℤ) (v : V) (q : ℤ) : V → ℤ :=
  fun w => d w - if w=v then q else 0

theorem cfActualRankInv_debitLeft31 (a b : V → ℕ) (d e : V → ℤ) (u : V) (q : ℤ) :
    cfActualRankInvBilinear31 a b (cfActualRankDebit31 d u q) e =
      cfActualRankInvBilinear31 a b d e - q * ∑ w, cfActualRankInvPair31 a b u w * e w := by
  simp only [cfActualRankInvBilinear31,cfActualRankDebit31,sub_mul,Finset.sum_sub_distrib]
  have h : (∑ v, (if v=u then q else 0) * ∑ w, cfActualRankInvPair31 a b v w * e w) =
      q * ∑ w, cfActualRankInvPair31 a b u w * e w := by
    rw [Finset.sum_eq_single u]
    · simp only [if_true]
    · intro v _ hn
      simp [hn]
    · simp
  rw [h]

theorem cfActualRankInv_debitRow31 (a b : V → ℕ) (e : V → ℤ) (u : V) (q : ℤ) (v : V) :
    (∑ w, cfActualRankInvPair31 a b v w * cfActualRankDebit31 e u q w) =
      (∑ w, cfActualRankInvPair31 a b v w * e w) - cfActualRankInvPair31 a b v u*q := by
  simp only [cfActualRankDebit31,mul_sub,Finset.sum_sub_distrib]
  have h : (∑ w, cfActualRankInvPair31 a b v w * (if w=u then q else 0)) =
      cfActualRankInvPair31 a b v u*q := by
    rw [Finset.sum_eq_single u]
    · simp only [if_true]
    · intro w _ hn
      simp [hn]
    · simp
  rw [h]

theorem cfActualRankInv_debitRight31 (a b : V → ℕ) (d e : V → ℤ) (u : V) (q : ℤ) :
    cfActualRankInvBilinear31 a b d (cfActualRankDebit31 e u q) =
      cfActualRankInvBilinear31 a b d e - q * ∑ w, cfActualRankInvPair31 a b w u * d w := by
  simp only [cfActualRankInvBilinear31,cfActualRankInv_debitRow31,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem cfActualRankInv_debitBoth31 (a b : V → ℕ) (d : V → ℤ) (u : V) (q : ℤ) :
    cfActualRankInvBilinear31 a b d d -
      cfActualRankInvBilinear31 a b (cfActualRankDebit31 d u q) (cfActualRankDebit31 d u q) =
        q * ((∑ w, cfActualRankInvPair31 a b u w*d w) + (∑ w, cfActualRankInvPair31 a b w u*d w)) := by
  have h := cfActualRankInv_debitRow31 a b d u q u
  have hz : cfActualRankInvPair31 a b u u = 0 := by simp [cfActualRankInvPair31]
  rw [hz,zero_mul,sub_zero] at h
  rw [cfActualRankInv_debitLeft31,cfActualRankInv_debitRight31,h]
  ring

#print axioms cfActualRankInv_debitLeft31
#print axioms cfActualRankInv_debitRow31
#print axioms cfActualRankInv_debitRight31
#print axioms cfActualRankInv_debitBoth31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
