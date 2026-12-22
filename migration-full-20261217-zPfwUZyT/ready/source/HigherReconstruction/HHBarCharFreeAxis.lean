import HigherReconstruction.HHBarCharActive

set_option linter.unusedSectionVars false

/-! Omitted variables in the actual ordinary presentation and in the
completed curved diagonal. No nonvanishing or division of Hessians is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial FormalShiftDerivatives FormalDividedDifference

variable {T : Finset I}

omit [Fintype I] [CharZero k] in
theorem free_derivative (hf : FormalCoordinateErasure.erase T F = F) {i : I} (hi : i ∈ T) :
    coordDeriv (R:=k) i F = 0 := by
  have h : FormalCoordinateErasure.erase T (FormalCoordinateErasure.erase {i} F) = FormalCoordinateErasure.erase T F := by
    rw [← erase_insert,Finset.insert_eq_of_mem hi]
  have e : FormalCoordinateErasure.erase {i} F = F := by
    conv_lhs => rw [← hf]
    rw [FormalCoordinateErasure.erase,FormalCoordinateErasure.erase,rescale_rescale,mul_comm,←rescale_rescale]
    exact h.trans hf
  conv_lhs => rw [←e]
  exact Flow.derivative_erase i F

omit [Fintype I] [CharZero k] in
theorem embedded_partial (f : P k I) (i : I) :
    coordDeriv (R:=Periodic k) i (embedPotential f) =
       embedPotential (coordDeriv (R:=k) i f) := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_partial,embedPotential,embedPotential,coeff_map,coeff_map,coeff_partial,map_mul,map_natCast]

omit [CharZero k] in
theorem average_zero (G : PairSeries (Periodic k) I) (i : I)
    (h : coordDeriv (R:=Periodic k) (Sum.inl i) G = 0) :
    average (k:=k) i G = 0 := by
  apply MvPowerSeries.ext
  intro m
  have q := congrArg (coeff m) h
  rw [coeff_partial,map_zero] at q
  let n := m (Sum.inl i) + 1
  let a := coeff (m+bump (Sum.inl i)) G
  have h' : (n : k) • a = 0 := by
    rw [Nat.cast_smul_eq_nsmul k, nsmul_eq_mul]
    exact q
  rw [coeff_average,map_zero,div_eq_inv_mul,mul_smul, h',smul_zero]

theorem omitted_average (hm : Flow.Maximal T F) {i : I} (hi : i ∈ T) :
    average (k:=k) i (subst (shift (R:=Periodic k)) (embedPotential F)) = 0 := by
  apply average_zero
  rw [shift_rule,embedded_partial,free_derivative hm.1 hi,embedPotential,map_zero,
      ← substAlgHom_apply shift_ok,map_zero]

theorem hEntry_zero (hm : Flow.Maximal T F) (i : Option I) (hi : freeAxis T i) :
    hEntry (embedPotential F) i = 0 := by
  funext j
  cases i with
  | none => cases j <;> rfl
  | some i =>
    cases j with
    | none => rfl
    | some j =>
      rw [hEntry, hCoeff, omitted_average hm hi, average_zero _ _ (map_zero _),
          ← substAlgHom_apply back_ok,map_zero,map_zero]
      rfl

theorem bTuple_some_zero (hm : Flow.Maximal T F) {i : I} (hi : i ∈ T) :
    bTuple (embedPotential F) (some i) = 0 := by
  rw [bTuple,FormalDiagonalSubstitution.b,omitted_average hm hi,
     ← substAlgHom_apply back_ok,map_zero,map_zero]

/-- A Koszul splitting independent of omitted variables. -/
def Adapted (T : Finset I) (b : I → P k I) : Prop :=
  (∀ i ∈ T, b i = 0) ∧ (∀ i ∈ T, ∀ j, coordDeriv (R:=k) i (b j) = 0)

def adapt (T : Finset I) (b : I → P k I) (i : I) : P k I :=
  if i ∈ T then 0 else FormalCoordinateErasure.erase T (b i)

omit [CharZero k] in
theorem adapt_splits (h : FormalCoordinateErasure.erase T F = F) (hb : Splits F b) : Splits F (adapt T b) := by
  have e := congrArg (FormalCoordinateErasure.erase T) hb
  unfold Splits at hb ⊢
  rw [map_sum,h] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  rw [map_mul,erase_X,adapt]
  split_ifs <;> simp

omit [Fintype I] [CharZero k] in
theorem adapted (T : Finset I) (b : I → P k I) : Adapted T (adapt T b) := by
  refine ⟨fun i hi => by simp [adapt,hi], ?_⟩
  intro i hi j
  unfold adapt
  split_ifs
  · exact map_zero _
  · apply free_derivative _ hi
    simp only [FormalCoordinateErasure.erase, rescale_rescale]
    have hh : (FormalCoordinateErasure.mask (R:=k) T) * FormalCoordinateErasure.mask T = FormalCoordinateErasure.mask T := by
      funext i
      by_cases e : i ∈ T <;> simp [FormalCoordinateErasure.mask,e]
    rw [hh]

#print axioms hEntry_zero
#print axioms bTuple_some_zero
#print axioms adapt_splits
#print axioms adapted
end HigherReconstruction.Characteristic.K
