import Mathlib.Topology.Algebra.Field

/-! Exact addition and product rules for genuine punctured slopes.
The limit statements use actual value limits and actual difference
quotients at one and the same origin, not a formal "jet" flag. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology
universe z
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
set_option maxHeartbeats 1200000

theorem cfPuncturedSlope_add31 (f g : K → K) (a b A B : K)
    (hf : Filter.Tendsto (fun t => (f t-a)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 A))
    (hg : Filter.Tendsto (fun t => (g t-b)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 B)) :
    Filter.Tendsto (fun t => (f t+g t-(a+b))/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (A+B)) := by
  have e : (fun t : K => (f t+g t-(a+b))/t) =
      (fun t : K => (f t-a)/t + (g t-b)/t) := by
    funext t
    rw [← add_div]
    congr 1
    ring
  rw [e]
  exact hf.add hg

theorem cfPuncturedSlope_mul31 (f g : K → K) (a b A B : K)
    (hgv : Filter.Tendsto g (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 b))
    (hf : Filter.Tendsto (fun t => (f t-a)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 A))
    (hg : Filter.Tendsto (fun t => (g t-b)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 B)) :
    Filter.Tendsto (fun t => (f t*g t-a*b)/t) (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (b*A+a*B)) := by
  have e : (fun t : K => (f t*g t-a*b)/t) =
      (fun t : K => g t*((f t-a)/t)+a*((g t-b)/t)) := by
    funext t
    calc
      (f t*g t-a*b)/t = (g t*(f t-a)+a*(g t-b))/t := by congr 1; ring
      _ = _ := by rw [add_div,mul_div_assoc,mul_div_assoc]
  rw [e]
  exact (hgv.mul hf).add ((tendsto_const_nhds : Filter.Tendsto (fun _ : K => a)
    (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 a)).mul hg)

#print axioms cfPuncturedSlope_add31
#print axioms cfPuncturedSlope_mul31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
