import HigherReconstruction.HHBCSourceDescent
/-! Reindex the two binary branches of the source seam. Every pre-cut
except its indicated endpoint occurs exactly once, also when m=0. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open DiscChart
open scoped BigOperators
variable {m : ℕ}

theorem left_seam_sum {V : Type*} [AddCommMonoid V] (f : Fin (m+2) → V) (h : f 0 = 0) :
    (∑ i, f i) = ∑ u : Fin (m+1), f u.succ := by
  rw [Fin.sum_univ_succ,h,zero_add]

theorem right_seam_sum {V : Type*} [AddCommMonoid V] (f : Fin (m+2) → V)
    (h : f (Fin.last (m+1)) = 0) :
    (∑ i, f i) = ∑ u : Fin (m+1), f u.castSucc := by
  rw [Fin.sum_univ_castSucc,h,add_zero]

theorem interior_seam_sum {V : Type*} [AddCommMonoid V] (left right : Fin (m+2) → V)
    (hl : left 0 = 0) (hr : right (Fin.last (m+1)) = 0) :
    (∑ i, (left i + right i)) =
      ∑ u : Fin (m+1), (left u.succ + right u.castSucc) := by
  simp only [Finset.sum_add_distrib]
  rw [left_seam_sum left hl,right_seam_sum right hr]

theorem left_seam_width (u : Fin (m+1)) :
    u.succ.val = u.val+1 ∧ (m+1)-u.succ.val = m-u.val := by
  constructor
  · rfl
  · change m+1-(u.val+1)=m-u.val
    omega

theorem right_seam_width (u : Fin (m+1)) :
    u.castSucc.val = u.val ∧ (m+1)-u.castSucc.val = (m-u.val)+1 := by
  constructor
  · rfl
  · change m+1-u.val=(m-u.val)+1
    have h := u.isLt
    omega

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {W : ℕ}
omit [CharZero k] in
theorem fixed_at_one_zero (o : Weight.Labels I) :
    asFixed (k:=k) (W:=W) o 0 = 0 := rfl

#print axioms interior_seam_sum
#print axioms left_seam_width
#print axioms right_seam_width
#print axioms fixed_at_one_zero
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
