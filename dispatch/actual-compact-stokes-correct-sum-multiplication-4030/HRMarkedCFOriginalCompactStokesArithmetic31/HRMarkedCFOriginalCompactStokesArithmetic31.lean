import Mathlib.Algebra.BigOperators.Ring.Finset
import HigherReconstruction.HRMarkedCFOriginalS2CleanSum31
import HigherReconstruction.HRMarkedCFOriginalS1DegenerateFaces31

/-! Arithmetic of the actual compact Stokes boundary. The exact
well-labelled real face integrals are read separately into the
actual original S2 and S1 matrices before summing. Only the named
real Stokes equality and its per-face pullback readbacks are inputs;
the signed normalization and dropping dirty S2 faces are internal. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration InteriorFace RealFace
open HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m}
  (D₂ : ∀ p : CFKontsevichOrderedS2Label31 b m, CFOriginalS2FaceInputs31 K (cfKontsevichOrderedS2ToRealFace31 G p))
  (D₁ : ∀ p : CFOriginalOrderedS1Label31 b, CFOriginalS1FaceInputs31 K p.val G)
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 170000

def cfOriginalCompactRawBoundary31 : CFOriginalCompactBoundaryLabels31 b m → K
  | .inl p =>
      let F := cfKontsevichOrderedS2ToRealFace31 G p
      let D := D₂ p
      koszulSign K F.exponent * D.integral (fun x =>
        (cfRealS2OriginalBoundaryMatrix31 F D.labels (D.P x) (D.Q x) (D.dP x) (D.dQ x) D.axes).det)
  | .inr p =>
      let D := D₁ p
      D.orient * D.integral D.originalDensity

/-- Named real analytic input: compact Stokes and each actual face
pullback. Boundary coefficients are unnormalized. No Clean condition,
weight equality, or target polynomial comparison is part of this
geometric input. -/
structure CFOriginalCompactIntegralRead31 where
  exterior : K
  boundary : CFOriginalCompactBoundaryLabels31 b m → K
  closed : exterior = 0
  stokes : letI := cfOriginalCompactBoundaryFintype31 b m
    exterior = ∑ q, boundary q
  readS2 : ∀ p, boundary (.inl p) = cfOriginalCompactRawBoundary31 D₂ D₁ (.inl p)
  readS1 : ∀ p, boundary (.inr p) = cfOriginalCompactRawBoundary31 D₂ D₁ (.inr p)

theorem cfOriginalCompactRawBoundary_stokesZero31 (H : CFOriginalCompactIntegralRead31 D₂ D₁) :
    letI := cfOriginalCompactBoundaryFintype31 b m
    (∑ q, cfOriginalCompactRawBoundary31 D₂ D₁ q) = 0 := by
  letI := cfOriginalCompactBoundaryFintype31 b m
  have he (q : CFOriginalCompactBoundaryLabels31 b m) :
      cfOriginalCompactRawBoundary31 D₂ D₁ q = H.boundary q := by
    cases q with
    | inl p => exact (H.readS2 p).symm
    | inr p => exact (H.readS1 p).symm
  exact (Finset.sum_congr rfl (fun q _ => he q)).trans (H.stokes.symm.trans H.closed)

variable [LinearOrder K] {k : Type} [Field k]

theorem cfOriginalCompactNormalizedBoundary_readS231 (A : Analytic K k)
    (p : CFKontsevichOrderedS2Label31 b m) :
    A.scalar (cfOriginalCompactRawBoundary31 D₂ D₁ (.inl p) / A.τ ^ G.arcs.card) =
      (D₂ p).originalValue A := rfl

theorem cfOriginalCompactNormalizedBoundary_readS131 (A : Analytic K k)
    (p : CFOriginalOrderedS1Label31 b) :
    A.scalar (cfOriginalCompactRawBoundary31 D₂ D₁ (.inr p) / A.τ ^ G.arcs.card) =
      (D₁ p).originalValue A := rfl

theorem cfOriginalCompactStokes_onlyCleanS231 (A : Analytic K k) (H : CFOriginalCompactIntegralRead31 D₂ D₁) :
    letI := cfOriginalOrderedS2Fintype31 b m
    (∑ p ∈ (Finset.univ.filter fun p => (cfKontsevichOrderedS2ToRealFace31 G p).Clean),
        (D₂ p).originalValue A) +
      (∑ q : CFOriginalOrderedS1Label31 b, (D₁ q).originalValue A) = 0 := by
  letI := cfOriginalOrderedS2Fintype31 b m
  letI := cfOriginalCompactBoundaryFintype31 b m
  let f (q : CFOriginalCompactBoundaryLabels31 b m) :=
    A.scalar (cfOriginalCompactRawBoundary31 D₂ D₁ q / A.τ ^ G.arcs.card)
  have h : (∑ q, f q) = 0 := by
    have hraw := cfOriginalCompactRawBoundary_stokesZero31 D₂ D₁ H
    have he : (∑ q, cfOriginalCompactRawBoundary31 D₂ D₁ q / A.τ ^ G.arcs.card) =
        (∑ q, cfOriginalCompactRawBoundary31 D₂ D₁ q) / A.τ ^ G.arcs.card := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    dsimp only [f]
    rw [← map_sum,he,hraw,zero_div,map_zero]
  rw [cfOriginalCompactBoundarySum_partition31 f] at h
  have h₂ : (∑ p : CFKontsevichOrderedS2Label31 b m, f (.inl p)) =
      ∑ p : CFKontsevichOrderedS2Label31 b m, (D₂ p).originalValue A :=
    Finset.sum_congr rfl fun p _ => cfOriginalCompactNormalizedBoundary_readS231 D₂ D₁ A p
  have h₁ : (∑ p : CFOriginalOrderedS1Label31 b, f (.inr p)) =
      ∑ p : CFOriginalOrderedS1Label31 b, (D₁ p).originalValue A :=
    Finset.sum_congr rfl fun p _ => cfOriginalCompactNormalizedBoundary_readS131 D₂ D₁ A p
  rw [h₂,h₁,cfOriginalS2Sum_onlyClean31 A D₂] at h
  exact h

#print axioms cfOriginalCompactRawBoundary_stokesZero31
#print axioms cfOriginalCompactNormalizedBoundary_readS231
#print axioms cfOriginalCompactNormalizedBoundary_readS131
#print axioms cfOriginalCompactStokes_onlyCleanS231
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
