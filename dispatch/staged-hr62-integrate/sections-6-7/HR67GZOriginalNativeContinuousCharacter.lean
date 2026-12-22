import HigherReconstruction.HR67GZOriginalWordLengthFloor
import HigherReconstruction.PDWeak

/-! A continuous character on the very same native completed path
coefficients kills every series with zero empty-word coordinates.
Only the test has finite support, not the series or its powers. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped BigOperators Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
local notation "T" => (Dual k (Test k I J q))

def originalNativeConvolutionPower (x : T) : ℕ → T
  | 0 => unit
  | n+1 => convolution (originalNativeConvolutionPower x n) x

theorem originalNativeConvolutionPower_floor (x : T)
    (hx : OriginalLengthFloor 1 (chart.values x)) (n : ℕ) :
    OriginalLengthFloor n (chart.values (originalNativeConvolutionPower x n)) := by
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    change OriginalLengthFloor (n+1)
      (chart.values (convolution (originalNativeConvolutionPower x n) x))
    rw [CoefficientDifferential.coeff_mul]
    exact originalLengthFloor_prod ih hx

/-- A weak-continuous scalar read is evaluation on a single native
finite-support test, so a long enough actual convolution power is
invisible to it. A field has no nonzero nilpotents. -/
theorem originalNativeContinuousCharacter_positive_zero
    (L : T →ₗ[k] k) (cont : @Continuous _ _ (weak k (Test k I J q)) ⊥ L)
    (one : L (unit (q:=q)) = 1)
    (mul : ∀ x y, L (convolution x y) = L x * L y)
    (x : T) (hx : OriginalLengthFloor 1 (chart.values x)) : L x = 0 := by
  obtain ⟨t,ht⟩ := continuous_eval_only L cont
  let N : ℕ := (∑ p ∈ t.support, p.arrows.length) + 1
  have hlen (p : q.Path) (hp : p ∈ t.support) : p.arrows.length < N := by
    apply Nat.lt_succ_of_le
    exact Finset.single_le_sum (f:=fun p : q.Path => p.arrows.length)
      (fun _ _ => Nat.zero_le _) hp
  have heval : originalNativeConvolutionPower x N t = 0 := by
    conv_lhs => rw [← Finsupp.sum_single t,Finsupp.sum,map_sum]
    refine Finset.sum_eq_zero ?_
    intro p hp
    have he : Finsupp.single p (t p) = (t p) • test k I J q p := by
      simp [test,Finsupp.smul_single]
    have hp₀ : chart.values (originalNativeConvolutionPower x N) p = 0 :=
      originalNativeConvolutionPower_floor x hx N p (hlen p hp)
    rw [he,map_smul,← chart_test,hp₀,smul_zero]
  have hpow (n : ℕ) : L (originalNativeConvolutionPower x n) = (L x)^n := by
    induction n with
    | zero => simpa only [originalNativeConvolutionPower,pow_zero] using one
    | succ n ih =>
      rw [originalNativeConvolutionPower,mul,ih,pow_succ]
  have hzero : (L x)^N = 0 := (hpow N).symm.trans ((ht _).trans heval)
  by_contra hn
  exact (pow_ne_zero N hn) hzero

#print axioms originalNativeConvolutionPower_floor
#print axioms originalNativeContinuousCharacter_positive_zero
end HigherReconstruction.PCDual.GZ.Literal
end
