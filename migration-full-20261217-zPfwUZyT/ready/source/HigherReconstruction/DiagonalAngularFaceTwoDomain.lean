import HigherReconstruction.DiagonalAngularFaceTwo
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace TwoAerial
variable [LinearOrder K] [IsStrictOrderedRing K]

theorem open_chart {e a c : K} (he : e ≠ 0) (h : radius (a,c) = 1)
    (hpos : 0 < 1 + e*c) (x : Fin n → K) (hx : StrictMono x) :
    ∃ t : OpenChart K 1 n, t.val = chart e a c x := by
  refine ⟨⟨chart e a c x,?_,?_,hx⟩,rfl⟩
  · intro i
    fin_cases i
    · exact zero_lt_one
    · exact hpos
  · intro i j hij
    have bad : aerial (chart e a c x) 0 ≠ aerial (chart e a c x) 1 := by
      intro H
      have ha : e*a = 0 := (congrArg Prod.fst H).symm
      have hc : e*c = 0 := by
        have hh : (1:K) = 1+e*c := congrArg Prod.snd H
        linear_combination -hh
      have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_left he
      have hc' : c = 0 := (mul_eq_zero.mp hc).resolve_left he
      simp [radius,ha',hc'] at h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (bad hij).elim
    · exact (bad hij.symm).elim
    · rfl

/-- On the unit-circle chart the four regular denominators are positive
at the face over an ordered field, in particular over the real chart. -/
theorem regular_at_face (a c x : K) (h : radius (a,c) = 1) :
    0 < radius (a,c) ∧ 0 < radius ((0,2):K × K) ∧
      0 < radius (x,-1) ∧ 0 < radius (x,1) := by
  obtain ⟨ha,hb,hc,hd⟩ := specialized_radii a c x h
  rw [ha,hb,hc,hd]
  have d := add_pos_of_nonneg_of_pos (mul_self_nonneg x) (zero_lt_one : (0:K) < 1)
  exact ⟨zero_lt_one,by positivity,d,d⟩

#print axioms open_chart
#print axioms regular_at_face
end TwoAerial

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

