import HigherReconstruction.DiagonalAngularFaceManyGrounds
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

theorem admissible (j : Fin n) {e y : K} (he : 0 < e) (hf : e < 1)
    (x : Fin n → K) (hx : StrictMono x)
    (below : ∀ i < j, x i < x j + e*y)
    (above : ∀ i > j, x j + e*y < x i) :
    ∃ U : OpenChart K 1 n, U.val = chart j e y x := by
  refine ⟨⟨chart j e y x,?_,?_,?_⟩,rfl⟩
  · intro i
    fin_cases i
    · exact zero_lt_one
    · exact he
  · intro i l h
    have hn : aerial (chart j e y x) 0 ≠ aerial (chart j e y x) 1 := by
      intro hu
      exact hf.ne (congrArg Prod.snd hu).symm
    fin_cases i <;> fin_cases l
    · rfl
    · exact (hn h).elim
    · exact (hn h.symm).elim
    · rfl
  · intro i l hil
    change (if i = j then x j + e*y else x i) < (if l = j then x j + e*y else x l)
    by_cases hi : i = j
    · subst i
      simpa [ne_of_gt hil] using above l hil
    · by_cases hl : l = j
      · subst l
        simpa [hi] using below i hil
      · simpa [hi,hl] using hx hil

theorem regular_other (j i : Fin n) (hi : i ≠ j) (x : Fin n → K) (hx : StrictMono x) :
    0 < radius (x i - x j,0) := by
  have hn : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hi (hx.injective h))
  simpa [radius,pow_two] using sq_pos_of_ne_zero (a:=x i-x j) hn

omit [IsStrictOrderedRing K] in
theorem jac_positive {e : K} (he : 0 < e) (y : K) (l : ℕ) :
    0 < (Matrix.fromBlocks (jac e y) 0 0 (1 : Matrix (Fin l) (Fin l) K)).det := by
  rwa [jac_with_external]

omit [IsStrictOrderedRing K] in
def marked (j : Fin n) (U : OpenChart K 1 n) (i : Fin n) : K :=
  if i = j then U.val (.inl (0,false)) else U.val (.inr i)

omit [IsStrictOrderedRing K] in
theorem chart_inverse (j : Fin n) (U : OpenChart K 1 n) :
    let e := U.val (.inl (0,true))
    let y := (U.val (.inr j)-U.val (.inl (0,false)))/e
    chart j e y (marked j U) = U.val := by
  intro e y
  have h : 0 < e := U.property.1 1
  funext i
  rcases i with ⟨i,q⟩|i
  · have h : i = 0 := Subsingleton.elim i 0
    subst i
    cases q <;> simp [chart,marked,e]
  · by_cases h' : i = j
    · subst i
      change (if j = j then marked j U j+e*y else _) = _
      rw [if_pos rfl]
      simp only [marked,if_true,y]
      rw [← mul_div_assoc,mul_comm e,mul_div_cancel_right₀ _ h.ne',add_sub_cancel]
    · simp [chart,marked,h']

/- Inverse differential in the same grouped orders as jac. It maps
(dt,de,dw) to (de,(dw-dt-y*de)/e,dt). -/
omit [LinearOrder K] [IsStrictOrderedRing K] in
def unjac (e y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,1,0; -(e⁻¹),-(y*e⁻¹),e⁻¹; 1,0,0]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unjac_det (e y : K) : (unjac e y).det = e⁻¹ := by
  simp [unjac,Matrix.det_fin_three]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unjac_mul {e : K} (he : e ≠ 0) (y : K) :
    unjac e y * jac e y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unjac,jac,Matrix.mul_apply,Fin.sum_univ_three,he,mul_comm]

theorem unjac_positive {e : K} (he : 0 < e) (y : K) (l : ℕ) :
    0 < (Matrix.fromBlocks (unjac e y) 0 0 (1 : Matrix (Fin l) (Fin l) K)).det := by
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,unjac_det]
  exact inv_pos.mpr he

#print axioms unjac_mul
#print axioms unjac_positive
#print axioms admissible
#print axioms regular_other
#print axioms jac_positive
#print axioms chart_inverse
end ManyGrounds

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

