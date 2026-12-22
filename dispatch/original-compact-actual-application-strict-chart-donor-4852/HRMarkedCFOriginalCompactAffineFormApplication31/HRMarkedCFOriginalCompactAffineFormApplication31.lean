import HigherReconstruction.HRMarkedCFOriginalCompactExteriorDensity31
import HigherReconstruction.HRMarkedCFOriginalCompactExteriorChartValues31

/-! Application boundary for the original real CF compactification:
Kontsevich, q-alg/9709040 §§5.1–5.2 and §6.2–6.4; Cattaneo–Felder,
math/0501540, Appendix A.8; Arnal–Manchon–Masmoudi, Pacific J. Math.
203(1), the boundary-orientation calculation.

The named external data are the topological inclusion of the actual
positive affine quotient, its density, the same smooth form read in
flat chart coordinates, and exterior calculus/Stokes/oriented
boundary integration on that compactification. No closedness or
final graph equation is assumed. The original line derivatives,
exterior omission, and zero extension have separate internal proofs. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration InteriorFace RealFace Filter
open scoped Topology BigOperators Classical
universe z u
variable {K : Type z} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [OrderClosedTopology K]
  [NeBot (𝓝[{t : K | t ≠ 0}] (0:K))]
variable {b m : ℕ} (G : Codim b m) {X : Type u} [TopologicalSpace X]
variable (D₂ : ∀ p : CFKontsevichOrderedS2Label31 b m,
    CFOriginalS2FaceInputs31 K (cfKontsevichOrderedS2ToRealFace31 G p))
variable (D₁ : ∀ p : CFOriginalOrderedS1Label31 b, CFOriginalS1FaceInputs31 K p.val G)
set_option maxHeartbeats 1800000

def cfOriginalCompactIntegralReadFromAffineForm31
    (j : Quotient (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m)) → X) (dense : DenseRange j)
    (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (coeff : OpenChart K b m → (Fin G.arcs.card → Chart K b m) → K)
    (read : ∀ x dirs, coeff x dirs = (cfOriginalCodimWedgeMatrix31 G x.val edges dirs).det)
    (frame : OpenChart K b m → Fin (G.arcs.card+1) → Chart K b m)
    (deriv : OpenChart K b m → Fin (G.arcs.card+1) → K)
    (slopes : ∀ x q, Tendsto (fun t =>
      (cfOriginalChartCoeffLine31 coeff x (frame x q) (fun i => frame x (q.succAbove i)) t -
       cfOriginalChartCoeffLine31 coeff x (frame x q) (fun i => frame x (q.succAbove i)) 0)/t)
      (𝓝[{t : K | t ≠ 0}] (0:K)) (𝓝 (deriv x q)))
    (scale : OpenChart K b m → K) (density : X → K) (cont : Continuous density)
    (exterior : ∀ x, density (j ((cfOriginalConfAffineOrbitHomeomorph31 (K:=K) (b:=b) (m:=m)).symm x)) =
      scale x * ∑ q : Fin (G.arcs.card+1), (-1:K)^q.val * deriv x q)
    (J : (X → K) → K) (Jzero : J 0 = 0)
    (boundary : CFOriginalCompactBoundaryLabels31 b m → K)
    (stokes : letI := cfOriginalCompactBoundaryFintype31 b m
      J density = ∑ q, boundary q)
    (readS2 : ∀ p, boundary (.inl p) = cfOriginalCompactRawBoundary31 D₂ D₁ (.inl p))
    (readS1 : ∀ p, boundary (.inr p) = cfOriginalCompactRawBoundary31 D₂ D₁ (.inr p)) :
    CFOriginalCompactIntegralRead31 D₂ D₁ := by
  let j' := j ∘ (cfOriginalConfAffineOrbitHomeomorph31 (K:=K) (b:=b) (m:=m)).symm
  have hd : DenseRange j' := cfOriginalConfNormalized_dense31 j dense
  have he (x : OpenChart K b m) : density (j' x) =
      scale x * cfOriginalCodimWedgeExteriorByOmission31 G x.val edges (frame x) :=
    (exterior x).trans (congrArg (fun v : K => scale x*v)
      (cfOriginalCompactExteriorByChartCoeff_read31 G edges coeff read x (frame x) (deriv x) (slopes x)))
  exact cfOriginalCompactIntegralReadFromDensity31 G D₂ D₁ j' hd edges frame scale density cont he
    J Jzero boundary stokes readS2 readS1

#print axioms cfOriginalCompactIntegralReadFromAffineForm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
