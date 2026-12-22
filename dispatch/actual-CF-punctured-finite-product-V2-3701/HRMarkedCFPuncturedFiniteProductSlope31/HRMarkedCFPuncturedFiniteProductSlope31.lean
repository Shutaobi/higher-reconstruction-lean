import Mathlib.Algebra.BigOperators.Ring.Finset
import HigherReconstruction.HRMarkedCFPuncturedSlopeAddMul31

/-! Differentiate an actual finite product along the punctured line.
The row coefficient is the usual sum over the unique differentiated
factor, not a product rule assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology BigOperators Classical
universe z w
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
variable {I : Type w} [DecidableEq I]
set_option maxHeartbeats 1450000

def cfFiniteProductSlopeCoeff31 (S : Finset I) (a d : I → K) : K :=
  ∑ i ∈ S, d i * ∏ j ∈ S.erase i, a j

omit [TopologicalSpace K] [IsTopologicalRing K] in
theorem cfFiniteProductSlopeCoeff_insert31 (S : Finset I) (i : I) (hi : i ∉ S) (a d : I → K) :
    cfFiniteProductSlopeCoeff31 (insert i S) a d =
      (∏ j ∈ S, a j)*d i + a i*cfFiniteProductSlopeCoeff31 S a d := by
  have e₀ : (insert i S).erase i = S := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_insert]
    constructor
    · rintro ⟨hne,rfl|hm⟩
      · exact (hne rfl).elim
      · exact hm
    · intro hm
      exact ⟨fun e => hi (e ▸ hm),Or.inr hm⟩
  have er (j : I) (hj : j ∈ S) : (insert i S).erase j = insert i (S.erase j) := by
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    ext k
    simp only [Finset.mem_erase,Finset.mem_insert]
    constructor
    · rintro ⟨hne,e|hk⟩
      · exact Or.inl e
      · exact Or.inr ⟨hne,hk⟩
    · rintro (e|⟨hne,hk⟩)
      · exact ⟨fun hkj => hji (hkj.symm.trans e),Or.inl e⟩
      · exact ⟨hne,Or.inr hk⟩
  unfold cfFiniteProductSlopeCoeff31
  rw [Finset.sum_insert hi,e₀,Finset.mul_sum,mul_comm (∏ j ∈ S, a j) (d i)]
  apply congrArg (fun w : K => d i*(∏ j ∈ S, a j)+w)
  apply Finset.sum_congr rfl
  intro j hj
  have hn : i ∉ S.erase j := fun hh => hi (Finset.mem_of_mem_erase hh)
  rw [er j hj,Finset.prod_insert hn]
  ring

theorem cfPuncturedFiniteProductSlope31 (S : Finset I) (f : I → K → K) (a d : I → K)
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (a i)))
    (hd : ∀ i ∈ S, Filter.Tendsto (fun t => (f i t-a i)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (d i))) :
    Filter.Tendsto (fun t => ∏ i ∈ S, f i t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (∏ i ∈ S, a i)) ∧
    Filter.Tendsto (fun t => ((∏ i ∈ S, f i t)-(∏ i ∈ S, a i))/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (cfFiniteProductSlopeCoeff31 S a d)) := by
  induction S using Finset.induction_on with
  | empty =>
    constructor
    · simpa only [Finset.prod_empty] using (tendsto_const_nhds : Filter.Tendsto
        (fun _ : K => (1:K)) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 1))
    · simpa only [Finset.prod_empty,sub_self,zero_div,cfFiniteProductSlopeCoeff31,Finset.sum_empty] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : K => (0:K)) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 0))
  | @insert i S hi ih =>
    have it := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hiV := hf i (Finset.mem_insert_self i S)
    have hiD := hd i (Finset.mem_insert_self i S)
    constructor
    · simpa only [Finset.prod_insert hi] using hiV.mul it.1
    · rw [cfFiniteProductSlopeCoeff_insert31 S i hi a d]
      simpa only [Finset.prod_insert hi] using
        (cfPuncturedSlope_mul31 (f i) (fun t => ∏ j ∈ S, f j t)
          (a i) (∏ j ∈ S, a j) (d i) (cfFiniteProductSlopeCoeff31 S a d) it.1 hiD it.2)

#print axioms cfFiniteProductSlopeCoeff_insert31
#print axioms cfPuncturedFiniteProductSlope31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
