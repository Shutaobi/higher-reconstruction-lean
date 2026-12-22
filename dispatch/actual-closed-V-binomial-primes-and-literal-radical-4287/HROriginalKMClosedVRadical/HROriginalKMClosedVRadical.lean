import HROriginalKMClosedVAxisPolynomial
import HROriginalKMClosedVBinomialPrimes
import HROriginalKMClosedVNilArithmetic
import HROriginalKMPrimeDivisorIntersection

/-! The exact radical of each of the five retained closed fibre
principal equations. Axis components and the actual Laurent component
are compared before taking intersections; no reduction is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
open HigherReconstruction.HROriginalKMPrimeDivisorIntersection
universe u
variable (K : Type u) [Field K]

private theorem Paxis : (Ideal.span {closedVp K}).IsPrime := by
  simpa only [closedVAxisIdeal, closedVAxisMark, closedVp, map_zero, sub_zero] using closedVAxisIdeal_prime K false 0
private theorem Qaxis : (Ideal.span {closedVq K}).IsPrime := by
  simpa only [closedVAxisIdeal, closedVAxisMark, closedVq, map_zero, sub_zero] using closedVAxisIdeal_prime K true 0
private theorem PaxisOne : (Ideal.span {closedVp K-1}).IsPrime := by
  simpa only [closedVAxisIdeal, closedVAxisMark, closedVp, map_one] using closedVAxisIdeal_prime K false 1
private theorem QaxisOne : (Ideal.span {1-closedVq K}).IsPrime := by
  rw [show 1-closedVq K = -(closedVq K-1) by ring, Ideal.span_singleton_neg]
  simpa only [closedVAxisIdeal, closedVAxisMark, closedVq, map_one] using closedVAxisIdeal_prime K true 1

private theorem Paxis_reads_p : closedVAxisRead K false 0 (closedVp K) = 0 := by
  change closedVAxisRead K false 0 (MvPolynomial.X false) = _
  rw [closedVAxisRead_selected, map_zero]
private theorem Paxis_reads_q : closedVAxisRead K false 0 (closedVq K) = Polynomial.X :=
  closedVAxisRead_other K false 0
private theorem Qaxis_reads_p : closedVAxisRead K true 0 (closedVp K) = Polynomial.X :=
  closedVAxisRead_other K true 0
private theorem Qaxis_reads_q : closedVAxisRead K true 0 (closedVq K) = 0 := by
  change closedVAxisRead K true 0 (MvPolynomial.X true) = _
  rw [closedVAxisRead_selected, map_zero]

private theorem Paxis_not (x : ClosedVPivotPoly K) (hx : closedVAxisRead K false 0 x ≠ 0) :
    x ∉ Ideal.span {closedVp K} := by
  intro h
  apply hx
  apply RingHom.mem_ker.mp
  rw [closedVAxisRead_ker]
  simpa only [closedVAxisIdeal, closedVAxisMark, closedVp, map_zero, sub_zero] using h
private theorem Qaxis_not (x : ClosedVPivotPoly K) (hx : closedVAxisRead K true 0 x ≠ 0) :
    x ∉ Ideal.span {closedVq K} := by
  intro h
  apply hx
  apply RingHom.mem_ker.mp
  rw [closedVAxisRead_ker]
  simpa only [closedVAxisIdeal, closedVAxisMark, closedVq, map_zero, sub_zero] using h

private theorem X_sub_one_nonzero : (Polynomial.X : Polynomial K) - 1 ≠ 0 := by
  intro h
  have h₀ := congrArg (fun f : Polynomial K => f.coeff 0) h
  simp at h₀

theorem closedVReducedEquation_radical (r : Fin 5) :
    (Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)}).IsRadical := by
  fin_cases r
  · change (Ideal.span {closedVp K*(1-closedVp K^2*closedVq K^3)}).IsRadical
    apply principalPrimeDivisor_radical (Paxis K) _ (closedVBinomial_zero_prime K).isRadical
    apply Paxis_not
    simp only [map_sub, map_one, map_mul, map_pow, Paxis_reads_p, Paxis_reads_q,
      zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, one_ne_zero, not_false_eq_true]
  · change (Ideal.span {closedVp K*closedVq K*(1-closedVp K*closedVq K^2)}).IsRadical
    rw [mul_assoc]
    apply principalPrimeDivisor_radical (Paxis K)
    · apply Paxis_not
      simp only [map_sub, map_one, map_mul, map_pow, Paxis_reads_p, Paxis_reads_q,
        zero_mul, sub_zero, mul_one]
      exact Polynomial.X_ne_zero
    · apply principalPrimeDivisor_radical (Qaxis K) _ (closedVBinomial_one_prime K).isRadical
      apply Qaxis_not
      simp only [map_sub, map_one, map_mul, map_pow, Qaxis_reads_p, Qaxis_reads_q,
        zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, one_ne_zero, not_false_eq_true]
  · change (Ideal.span {closedVp K*closedVq K*(1-closedVq K)}).IsRadical
    rw [mul_assoc]
    apply principalPrimeDivisor_radical (Paxis K)
    · apply Paxis_not
      rw [map_mul, map_sub, map_one, Paxis_reads_q]
      exact mul_ne_zero Polynomial.X_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (X_sub_one_nonzero K))))
    · apply principalPrimeDivisor_radical (Qaxis K) _ (QaxisOne K).isRadical
      apply Qaxis_not
      rw [map_sub, map_one, Qaxis_reads_q, sub_zero]
      exact one_ne_zero
  · change (Ideal.span {closedVp K*closedVq K*(closedVp K-1)}).IsRadical
    rw [mul_comm (closedVp K) (closedVq K), mul_assoc]
    apply principalPrimeDivisor_radical (Qaxis K)
    · apply Qaxis_not
      rw [map_mul, map_sub, map_one, Qaxis_reads_p]
      exact mul_ne_zero Polynomial.X_ne_zero (X_sub_one_nonzero K)
    · apply principalPrimeDivisor_radical (Paxis K) _ (PaxisOne K).isRadical
      apply Paxis_not
      rw [map_sub, map_one, Paxis_reads_p, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
  · change (Ideal.span {closedVq K*(1-closedVp K^2*closedVq K)}).IsRadical
    apply principalPrimeDivisor_radical (Qaxis K) _ (closedVBinomial_four_prime K).isRadical
    apply Qaxis_not
    rw [map_sub, map_one, map_mul, Qaxis_reads_q, mul_zero, sub_zero]
    exact one_ne_zero

theorem closedVPrincipalIdeal_le_reduced (r : Fin 5) :
    Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)} ≤
      Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)} := by
  apply Ideal.span_le.mpr
  intro z hz
  rw [Set.mem_singleton_iff.mp hz, closedVPrincipal_factor]
  exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

theorem closedVPrincipalIdeal_radical (r : Fin 5) :
    (Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)}).radical =
      Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)} := by
  apply le_antisymm
  · have h := Ideal.radical_mono (closedVPrincipalIdeal_le_reduced K r)
    rwa [Ideal.radical_eq_iff.mpr (closedVReducedEquation_radical K r)] at h
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact Ideal.mem_radical.mpr ⟨2, Ideal.mem_span_singleton.mpr (closedVReduced_sq_dvd r _ _)⟩

#print axioms closedVReducedEquation_radical
#print axioms closedVPrincipalIdeal_le_reduced
#print axioms closedVPrincipalIdeal_radical
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
