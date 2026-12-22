import HigherReconstruction.HRMarkedCFOriginalCodimWedgeActualSlope31
import HigherReconstruction.HRMarkedCFOriginalCodimWedgeExteriorOmission31

/-! Compare the derivatives of the original exterior form in its
actual printed open coordinate directions. Equality of the smooth
chart coefficient near each basepoint, not an assumed equality of
derivatives, identifies those derivatives with the literal original
wedge jet. The alternating exterior value follows. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus Filter
open scoped Topology BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] {b m : ℕ}
set_option maxHeartbeats 1550000

theorem cfOriginalCompactOmittedSlope_read31
    [NeBot (𝓝[{t : K | t ≠ 0}] (0:K))]
    (G : Codim b m) (x : OpenChart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m)
    (curve : Fin (G.arcs.card+1) → K → K) (deriv : Fin (G.arcs.card+1) → K)
    (base : ∀ q, curve q 0 =
      (cfOriginalCodimWedgeMatrix31 G x.val edges (fun i => v (q.succAbove i))).det)
    (near : ∀ q, ∀ᶠ t in 𝓝[{t : K | t ≠ 0}] (0:K), curve q t =
      (cfOriginalCodimWedgeMatrix31 G (x.val+t • v q) edges (fun i => v (q.succAbove i))).det)
    (hDeriv : ∀ q, Tendsto (fun t => (curve q t - curve q 0)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (deriv q))) :
    ∀ q, deriv q = cfOriginalCodimWedgeJet31 G x.val edges (v q) (fun i => v (q.succAbove i)) := by
  intro q
  refine tendsto_nhds_unique (hDeriv q) ?_
  apply (cfOriginalCodimWedgeActualSlope_tendsto31 G x edges (v q) (fun i => v (q.succAbove i))).congr'
  filter_upwards [near q] with t ht
  exact congrArg₂ (fun a b : K => (a-b)/t) ht.symm (base q).symm

theorem cfOriginalCompactExteriorByLocalSlopes_read31
    [NeBot (𝓝[{t : K | t ≠ 0}] (0:K))]
    (G : Codim b m) (x : OpenChart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m)
    (curve : Fin (G.arcs.card+1) → K → K) (deriv : Fin (G.arcs.card+1) → K)
    (base : ∀ q, curve q 0 =
      (cfOriginalCodimWedgeMatrix31 G x.val edges (fun i => v (q.succAbove i))).det)
    (near : ∀ q, ∀ᶠ t in 𝓝[{t : K | t ≠ 0}] (0:K), curve q t =
      (cfOriginalCodimWedgeMatrix31 G (x.val+t • v q) edges (fun i => v (q.succAbove i))).det)
    (hDeriv : ∀ q, Tendsto (fun t => (curve q t - curve q 0)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (deriv q))) :
    (∑ q : Fin (G.arcs.card+1), (-1:K)^q.val * deriv q) =
      cfOriginalCodimWedgeExteriorByOmission31 G x.val edges v := by
  apply Finset.sum_congr rfl
  intro q _
  rw [cfOriginalCompactOmittedSlope_read31 G x edges v curve deriv base near hDeriv q]

#print axioms cfOriginalCompactOmittedSlope_read31
#print axioms cfOriginalCompactExteriorByLocalSlopes_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
