import HigherReconstruction.DiagonalAngularFaceManyDomain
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

namespace ManyGrounds
variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Every point of the asserted product chamber is approached along an
admissible positive-scale interval, not merely at selected scales. -/
theorem approaches (j : Fin n) (y : K) (x : Fin n → K) (hx : StrictMono x) :
    ∃ d : K, 0 < d ∧ ∀ e, 0 < e → e < d → ∃ U : OpenChart K 1 n,
      U.val = chart j e y x := by
  let gap : Fin n → K := fun i => if i = j then 1 else |x i-x j|
  let margins : Finset K := Finset.univ.image gap
  have hn : margins.Nonempty := ⟨gap j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  let m := margins.min' hn
  have mm (i : Fin n) : m ≤ gap i :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have mp : 0 < m := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem margins hn)
    change gap i = m at hi
    rw [← hi]
    by_cases hi : i = j
    · simp [gap,hi,zero_lt_one]
    · rw [show gap i = |x i-x j| by simp [gap,hi]]
      exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hi (hx.injective h)))
  have m1 : m ≤ 1 := by simpa [gap] using mm j
  have yp : 0 < |y|+1 := by positivity
  refine ⟨m/(|y|+1),div_pos mp yp,?_⟩
  intro e he hd
  have hmul : e*(|y|+1) < m := (lt_div_iff₀ yp).mp hd
  have ey : |e*y| < m := by
    rw [abs_mul,abs_of_pos he]
    have := mul_lt_mul_of_pos_left (lt_add_of_pos_right |y| zero_lt_one) he
    exact this.trans hmul
  have e1 : e < 1 := by
    have t := mul_nonneg he.le (abs_nonneg y)
    rw [mul_add,mul_one] at hmul
    exact (le_add_of_nonneg_left t).trans_lt (hmul.trans_le m1)
  apply admissible j he e1 x hx
  · intro i hi
    have hix := hx hi
    have g := mm i
    rw [show gap i = |x i-x j| by simp [gap,hi.ne],
      abs_of_neg (sub_neg.mpr hix)] at g
    have h := (abs_lt.mp (ey.trans_le g)).1
    linarith
  · intro i hi
    have hix := hx hi
    have g := mm i
    rw [show gap i = |x i-x j| by simp [gap,hi.ne'],
      abs_of_pos (sub_pos.mpr hix)] at g
    have h := (abs_lt.mp (ey.trans_le g)).2
    linarith

#print axioms approaches
end ManyGrounds

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

