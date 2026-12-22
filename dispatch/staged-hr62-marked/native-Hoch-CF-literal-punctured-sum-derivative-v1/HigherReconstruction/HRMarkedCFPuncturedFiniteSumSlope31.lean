import HigherReconstruction.HRMarkedCFPuncturedSlopeAddMul31

/-! Exact finite sums of actual punctured slopes and recovery of the
value limit from a finite slope. Used on literal graph determinant
terms, with the integer permutation sign not differentiated. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology BigOperators Classical
universe z w
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
set_option maxHeartbeats 1350000

theorem cfPuncturedValue_ofSlope31 (f : K → K) (a D : K)
    (hf : Filter.Tendsto (fun t => (f t-a)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 D)) :
    Filter.Tendsto f (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 a) := by
  have ht : Filter.Tendsto (fun t : K => t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha : Filter.Tendsto (fun _ : K => a) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 a) := tendsto_const_nhds
  have H : Filter.Tendsto (fun t : K => a+t*((f t-a)/t))
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 a) := by
    simpa only [zero_mul,add_zero] using ha.add (ht.mul hf)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:K)) (s := {t : K | t ≠ 0})] with t hn
  rw [mul_comm t,div_mul_cancel₀ _ hn]
  ring

theorem cfPuncturedSlope_constMul31 (q : K) (f : K → K) (a D : K)
    (hf : Filter.Tendsto (fun t => (f t-a)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 D)) :
    Filter.Tendsto (fun t => (q*f t-q*a)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (q*D)) := by
  have e : (fun t => (q*f t-q*a)/t) = (fun t => q*((f t-a)/t)) := by
    funext t
    rw [← mul_sub,mul_div_assoc]
  rw [e]
  exact (tendsto_const_nhds : Filter.Tendsto (fun _ : K => q) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 q)).mul hf

theorem cfPuncturedFiniteSumSlope31 {I : Type w} [DecidableEq I] (S : Finset I)
    (f : I → K → K) (a D : I → K)
    (hf : ∀ i ∈ S, Filter.Tendsto (fun t => (f i t-a i)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (D i))) :
    Filter.Tendsto (fun t => ((∑ i ∈ S,f i t)-(∑ i ∈ S,a i))/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (∑ i ∈ S,D i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,sub_self,zero_div] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : K => (0:K)) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 0))
  | @insert i S hi ih =>
    have H := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using
      (cfPuncturedSlope_add31 (f i) (fun t => ∑ j ∈ S,f j t) (a i) (∑ j ∈ S,a j) (D i) (∑ j ∈ S,D j)
        (hf i (Finset.mem_insert_self i S)) H)

#print axioms cfPuncturedValue_ofSlope31
#print axioms cfPuncturedSlope_constMul31
#print axioms cfPuncturedFiniteSumSlope31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
