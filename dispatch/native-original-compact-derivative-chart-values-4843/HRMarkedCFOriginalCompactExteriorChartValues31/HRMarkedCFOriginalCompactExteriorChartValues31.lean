import HigherReconstruction.HRMarkedCFOriginalOpenChartLine31
import HigherReconstruction.HRMarkedCFOriginalCompactExteriorJetRead31

/-! Only the true smooth coefficient at actual chart points is
needed. The genuine affine line in the same open domain reads that
coefficient near zero, so exact local directional convergence and
the printed coordinate derivative formula suffice for the compact
exterior read. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus Filter
open scoped Topology BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [IsTopologicalRing K] [ContinuousInv₀ K] [OrderClosedTopology K] {b m : ℕ}
set_option maxHeartbeats 1450000

def cfOriginalChartCoeffLine31 {r : ℕ}
    (coeff : OpenChart K b m → (Fin r → Chart K b m) → K)
    (x : OpenChart K b m) (v : Chart K b m) (dirs : Fin r → Chart K b m) (t : K) : K :=
  if h : x.val+t • v ∈ cfOriginalOpenChartDomain31 K b m then coeff ⟨x.val+t • v,h⟩ dirs else 0

omit [IsStrictOrderedRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [ContinuousInv₀ K] [OrderClosedTopology K] in
theorem cfOriginalChartCoeffLine_base31 (G : Codim b m) (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (coeff : OpenChart K b m → (Fin G.arcs.card → Chart K b m) → K)
    (read : ∀ x dirs, coeff x dirs = (cfOriginalCodimWedgeMatrix31 G x.val edges dirs).det)
    (x : OpenChart K b m) (v : Chart K b m) (dirs : Fin G.arcs.card → Chart K b m) :
    cfOriginalChartCoeffLine31 coeff x v dirs 0 = (cfOriginalCodimWedgeMatrix31 G x.val edges dirs).det := by
  have h : x.val+(0:K) • v ∈ cfOriginalOpenChartDomain31 K b m := by
    rw [zero_smul,add_zero]
    exact x.property
  rw [cfOriginalChartCoeffLine31,dif_pos h,read]
  change (cfOriginalCodimWedgeMatrix31 G (x.val+(0:K) • v) edges dirs).det =
    (cfOriginalCodimWedgeMatrix31 G x.val edges dirs).det
  rw [zero_smul,add_zero]

omit [IsStrictOrderedRing K] [ContinuousInv₀ K] in
theorem cfOriginalChartCoeffLine_near31 (G : Codim b m) (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (coeff : OpenChart K b m → (Fin G.arcs.card → Chart K b m) → K)
    (read : ∀ x dirs, coeff x dirs = (cfOriginalCodimWedgeMatrix31 G x.val edges dirs).det)
    (x : OpenChart K b m) (v : Chart K b m) (dirs : Fin G.arcs.card → Chart K b m) :
    ∀ᶠ t in 𝓝[{t : K | t ≠ 0}] (0:K),
      cfOriginalChartCoeffLine31 coeff x v dirs t =
        (cfOriginalCodimWedgeMatrix31 G (x.val+t • v) edges dirs).det := by
  filter_upwards [cfOriginalOpenChartLine_punctured31 x v] with t h
  rw [cfOriginalChartCoeffLine31,dif_pos h,read]

theorem cfOriginalCompactExteriorByChartCoeff_read31
    [NeBot (𝓝[{t : K | t ≠ 0}] (0:K))]
    (G : Codim b m) (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (coeff : OpenChart K b m → (Fin G.arcs.card → Chart K b m) → K)
    (read : ∀ x dirs, coeff x dirs = (cfOriginalCodimWedgeMatrix31 G x.val edges dirs).det)
    (x : OpenChart K b m) (v : Fin (G.arcs.card+1) → Chart K b m)
    (deriv : Fin (G.arcs.card+1) → K)
    (hDeriv : ∀ q, Tendsto (fun t =>
      (cfOriginalChartCoeffLine31 coeff x (v q) (fun i => v (q.succAbove i)) t -
       cfOriginalChartCoeffLine31 coeff x (v q) (fun i => v (q.succAbove i)) 0)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (deriv q))) :
    (∑ q : Fin (G.arcs.card+1), (-1:K)^q.val * deriv q) =
      cfOriginalCodimWedgeExteriorByOmission31 G x.val edges v :=
  cfOriginalCompactExteriorByLocalSlopes_read31 G x edges v
    (fun q => cfOriginalChartCoeffLine31 coeff x (v q) (fun i => v (q.succAbove i))) deriv
    (fun q => cfOriginalChartCoeffLine_base31 G edges coeff read x (v q) _)
    (fun q => cfOriginalChartCoeffLine_near31 G edges coeff read x (v q) _) hDeriv

#print axioms cfOriginalChartCoeffLine_base31
#print axioms cfOriginalChartCoeffLine_near31
#print axioms cfOriginalCompactExteriorByChartCoeff_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
