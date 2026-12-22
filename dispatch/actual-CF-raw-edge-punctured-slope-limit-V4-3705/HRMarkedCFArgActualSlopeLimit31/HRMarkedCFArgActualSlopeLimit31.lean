import HigherReconstruction.HRMarkedCFArgSlopeExtension31
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.FunProp

/-! The true punctured difference quotient of the *same* argument
one-form has the checked first jet as limit when the base point
is not a pole. No assumption that an arbitrary Taylor coefficient
supplies the derivative. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology
universe z
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
set_option maxHeartbeats 1350000

omit [ContinuousInv₀ K] in
theorem cfArgRadiusAlong_continuous31 (x v : K × K) :
    Continuous (fun t : K => radius (x+t • v)) := by
  change Continuous (fun t : K => (x.1+t*v.1)*(x.1+t*v.1)+(x.2+t*v.2)*(x.2+t*v.2))
  fun_prop

theorem cfArgSlopeExtension_contAt31 (x v h : K × K) (hx : radius x ≠ 0) :
    ContinuousAt (cfArgSlopeExtension31 x v h) 0 := by
  have hn : Continuous (fun t => cfArgArea31 v h * radius x -
      cfArgArea31 x h * cfArgRadiusDirection31 x v - t*(cfArgArea31 x h*radius v)) := by fun_prop
  have hd : Continuous (fun t : K => radius (x+t • v) * radius x) :=
    (cfArgRadiusAlong_continuous31 x v).mul continuous_const
  have hz : radius (x+(0:K) • v)*radius x ≠ 0 := by
    simpa only [zero_smul,add_zero] using mul_ne_zero hx hx
  exact hn.continuousAt.div hd.continuousAt hz

variable [T1Space K]
theorem cfArgActualSlope_tendsto31 (x v h : K × K) (hx : radius x ≠ 0) :
    Filter.Tendsto (fun t : K => (dArg (x+t • v) h - dArg x h)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (cfArgFirstJet31 x v h)) := by
  have ho : IsOpen {a : K | a ≠ 0} := (isClosed_singleton : IsClosed ({0}:Set K)).isOpen_compl
  have hh : IsOpen {t : K | radius (x+t • v) ≠ 0} :=
    (cfArgRadiusAlong_continuous31 x v).isOpen_preimage _ ho
  have he : ∀ᶠ t in 𝓝 (0:K), radius (x+t • v) ≠ 0 := by
    apply hh.mem_nhds
    change radius (x+(0:K) • v) ≠ 0
    simpa only [zero_smul,add_zero] using hx
  have H : Filter.Tendsto (cfArgSlopeExtension31 x v h)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (cfArgFirstJet31 x v h)) := by
    simpa only [cfArgSlopeExtension_zero31] using
      (cfArgSlopeExtension_contAt31 x v h hx).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {t : K | t ≠ 0}))
  apply H.congr'
  filter_upwards [he.filter_mono (nhdsWithin_le_nhds (s := {t : K | t ≠ 0})),
    self_mem_nhdsWithin (a := (0:K)) (s := {t : K | t ≠ 0})] with t hXt ht
  exact (cfArgSlopeExtension_original31 x v h ht hx hXt).symm

#print axioms cfArgRadiusAlong_continuous31
#print axioms cfArgSlopeExtension_contAt31
#print axioms cfArgActualSlope_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
