import HigherReconstruction.DiagonalSection31CFOriginalMagnificationGraftPath31

/-! Algebra on the literal ARRTW-style affine path for one retained
child node. The same labels are understood to lie below this child.
Only the preceding, removed nodes have positive radii. The retained
normal itself is not inverted; this equality also holds at its zero
face. These are actual affine coordinates once the path has been
read in a chart, not an installer of the published corner atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31GraftMergedChild31 (common : List CF31MagnifyingStep)
    (child : CF31MagnifyingStep) : CF31MagnifyingStep :=
  (cf31GraftPath common child.1, cf31GraftScale common * child.2)

theorem cf31GraftMergedChild_read31
    (common deeper : List CF31MagnifyingStep) (child : CF31MagnifyingStep) (w : ℝ × ℝ) :
    cf31GraftPath (common ++ (child :: deeper)) w =
      cf31GraftPath (cf31GraftMergedChild31 common child :: deeper) w := by
  rw [cf31GraftPath_append31]
  change cf31GraftPath common (child.1 + child.2 • cf31GraftPath deeper w) =
    cf31GraftPath common child.1 +
      (cf31GraftScale common * child.2) • cf31GraftPath deeper w
  have H := cf31GraftPath_sub31 common
    (child.1 + child.2 • cf31GraftPath deeper w) child.1
  rw [add_sub_cancel_left, smul_smul] at H
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)

theorem cf31GraftMergedChild_zero31
    (common : List CF31MagnifyingStep) (child : CF31MagnifyingStep)
    (h : ∀ a ∈ common, 0 < a.2) :
    (cf31GraftMergedChild31 common child).2 = 0 ↔ child.2 = 0 := by
  change cf31GraftScale common * child.2 = 0 ↔ child.2 = 0
  exact ⟨fun e => (mul_eq_zero.mp e).resolve_left (cf31GraftScale_pos31 common h).ne',
    fun e => by rw [e, mul_zero]⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31GraftMergedChild_read31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31GraftMergedChild_zero31
