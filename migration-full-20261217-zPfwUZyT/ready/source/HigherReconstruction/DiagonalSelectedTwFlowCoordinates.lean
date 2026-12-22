import HigherReconstruction.HHBarCharHExtPolarGrowth
import HigherReconstruction.PeifferCountNatural
import HigherReconstruction.HHBarCharHExtDeep
import HigherReconstruction.HHBarCharResidualCoordinates
/-!
# Arbitrary logarithmic derivations are determined by the coordinates
No continuity hypothesis. If a derivation kills all variables, decompose
each series once and iterate one more step in the maximal ideal filtration.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalDiagonalHessian
open ContactDescent.Small ContactFormal.Series DiagonalMixed Axis.Residual.Small
variable {I k h : Type} [Field k] [Field h] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4800

omit [DecidableEq I] in
theorem vanishes (D : FieldD k I) (dx : ∀ i, D (X i) = 0) (n : ℕ) (f : P k I) :
    D f ∈ IsLocalRing.maximalIdeal (P k I)^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have dc : D (C (constantCoeff f)) = 0 := D.map_algebraMap _
    obtain ⟨b,hb⟩ := exists_splitting (f - C (constantCoeff f)) (by simp)
    have p := congrArg D hb
    unfold Splits at hb
    change D (∑ i, X i * b i) = D (f - C (constantCoeff f)) at p
    rw [map_sub,dc,sub_zero,map_sum] at p
    rw [← p,pow_succ']
    apply Ideal.sum_mem
    intro i _
    rw [D.leibniz,dx,smul_zero,add_zero,smul_eq_mul]
    have xi : X i ∈ IsLocalRing.maximalIdeal (P k I) := by
      change ¬ IsUnit _
      rw [MvPowerSeries.isUnit_iff_constantCoeff,constantCoeff_X]
      exact not_isUnit_zero
    exact Ideal.mul_mem_mul xi (ih (b i))

theorem from_coordinates (D : FieldD k I) (f : P k I) :
    D f = ∑ i, D (X i) * coordDeriv (R:=k) i f := by
  let v := fun i => D (X i)
  let V := Flow.vector v
  have dx (i : I) : (D-V) (X i) = 0 := by
    change D (X i) - Flow.vector v (X i) = 0
    rw [Flow.vector_X]
    exact sub_self _
  have e : (D-V) f = 0 := by
    ext m
    rw [map_zero]
    have u := vanishes (D-V) dx (m.degree + 1) f
    rw [variables_eq,coord_mem_pow_iff] at u
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m.degree) u)
  exact (sub_eq_zero.mp (show D f - V f = 0 from e)).trans (Flow.vector_eval v f)

omit [Fintype I] in
theorem partial_map (ι : k →+* h) (f : P k I) (i : I) :
    coordDeriv (R:=h) i (MvPowerSeries.map ι f) =
      MvPowerSeries.map ι (coordDeriv (R:=k) i f) := by
  ext d
  rw [coeff_partial,coeff_map,coeff_map,coeff_partial,map_mul,map_natCast]

theorem erase_map (ι : k →+* h) (T : Finset I) (f : P k I) :
    erase T (MvPowerSeries.map ι f) = MvPowerSeries.map ι (erase T f) := by
  induction T using Finset.induction_on generalizing f with
  | empty => rw [erase_whole _ (by simp),erase_whole _ (by simp)]
  | @insert i T _ ih =>
    rw [erase_insert,erase_insert,← ih (erase {i} f)]
    congr 1
    ext d
    simp only [coeff_erase_single,coeff_map]
    split_ifs <;> simp

#print axioms vanishes
#print axioms from_coordinates
#print axioms partial_map
#print axioms erase_map
end HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
end
