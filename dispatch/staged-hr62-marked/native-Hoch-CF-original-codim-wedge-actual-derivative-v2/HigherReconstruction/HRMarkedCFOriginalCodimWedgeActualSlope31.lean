import HigherReconstruction.HRMarkedCFOriginalCodimWedgeOrderedMatrix31
import HigherReconstruction.HRMarkedCFOriginalActualEdgeSlope31
import HigherReconstruction.HRMarkedCFPuncturedFiniteProductSlope31
import HigherReconstruction.HRMarkedCFPuncturedFiniteSumSlope31

/-! The determinant of the actual ordered codimension graph on its
original open chart has the literal edge-by-edge directional
coefficient as a true punctured limit. No formal differential is
assumed equal to this derivative. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus
open scoped Topology BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {b m : ℕ}
set_option maxHeartbeats 1750000

theorem cfOriginalCodimWedgeActualSlope_tendsto31 (G : Codim b m) (x : OpenChart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (d : Chart K b m) (w : Fin G.arcs.card → Chart K b m) :
    Filter.Tendsto (fun t : K => ((cfOriginalCodimWedgeMatrix31 G (x.val+t • d) edges w).det -
      (cfOriginalCodimWedgeMatrix31 G x.val edges w).det)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (cfOriginalCodimWedgeJet31 G x.val edges d w)) := by
  let I := Fin G.arcs.card
  let P := Equiv.Perm I
  let f (σ : P) (i : I) (t : K) := form (x.val+t • d) (w (σ i)) (edges i).val.1 (edges i).val.2
  let a (σ : P) (i : I) := form x.val (w (σ i)) (edges i).val.1 (edges i).val.2
  let u (σ : P) (i : I) := cfOriginalEdgeFirstJet31 x.val d (w (σ i)) (edges i).val.1 (edges i).val.2
  let c (σ : P) : K := ((Equiv.Perm.sign σ : ℤ) : K)
  have hD (σ : P) (i : I) : Filter.Tendsto (fun t => (f σ i t-a σ i)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (u σ i)) :=
    cfOriginalOpenEdgeActualSlope_tendsto31 x d (w (σ i)) (edges i).val.1 (edges i).val.2
      (G.proper (edges i).val (edges i).property)
  have hV (σ : P) (i : I) : Filter.Tendsto (f σ i)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (a σ i)) :=
    cfPuncturedValue_ofSlope31 (f σ i) (a σ i) (u σ i) (hD σ i)
  let F (σ : P) (t : K) := c σ * ∏ i : I, f σ i t
  let A (σ : P) := c σ * ∏ i : I, a σ i
  let U (σ : P) := c σ * cfFiniteProductSlopeCoeff31 Finset.univ (a σ) (u σ)
  have hσ (σ : P) : Filter.Tendsto (fun t => (F σ t-A σ)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (U σ)) := by
    have hpi := (cfPuncturedFiniteProductSlope31 (Finset.univ : Finset I) (f σ) (a σ) (u σ)
      (fun i _ => hV σ i) (fun i _ => hD σ i)).2
    exact cfPuncturedSlope_constMul31 (c σ) (fun t => ∏ i : I, f σ i t)
      (∏ i : I, a σ i) (cfFiniteProductSlopeCoeff31 Finset.univ (a σ) (u σ)) hpi
  have H : Filter.Tendsto (fun t => ((∑ σ : P, F σ t)-(∑ σ : P, A σ))/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (cfOriginalCodimWedgeJet31 G x.val edges d w)) :=
    cfPuncturedFiniteSumSlope31 (Finset.univ : Finset P) F A U (fun σ _ => hσ σ)
  have hF (t : K) : (cfOriginalCodimWedgeMatrix31 G (x.val+t • d) edges w).det = ∑ σ : P, F σ t :=
    cfOriginalCodimWedgeDet_apply31 G (x.val+t • d) edges w
  have hA : (cfOriginalCodimWedgeMatrix31 G x.val edges w).det = ∑ σ : P, A σ :=
    cfOriginalCodimWedgeDet_apply31 G x.val edges w
  apply H.congr'
  exact Filter.Eventually.of_forall fun t =>
    (congrArg₂ (fun u v : K => (u-v)/t) (hF t) hA).symm

#print axioms cfOriginalCodimWedgeActualSlope_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
