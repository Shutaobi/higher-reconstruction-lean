import HigherReconstruction.DiagonalSection31CFOriginalA8CornerFirstJetUnique31
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Algebra.Module.Determinant

/-! In a given genuine corner overlap, the forward and reverse ambient
extensions compose to the identity on the strictly inward points.
The first-jet uniqueness already proved for that same corner sector
forces their differentials to be inverse at its boundary as well. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Topology

variable {b n : ℕ}

theorem cf31OriginalA8_cornerTransitionLeftJet31
    (C : Finset (Slot b n)) (O P : Set (Chart ℝ b n)) (hO : IsOpen O) (hP : IsOpen P)
    (t u : Chart ℝ b n → Chart ℝ b n)
    (ht : ContDiffOn ℝ 1 t O) (hu : ContDiffOn ℝ 1 u P) (hmap : Set.MapsTo t O P)
    (hi : Set.EqOn (u ∘ t) id (O ∩ cf31A8CornerStrict C))
    (y : Chart ℝ b n) (hy : y ∈ O ∩ cf31A8CornerSector C) :
    (fderiv ℝ u (t y)).comp (fderiv ℝ t y) = ContinuousLinearMap.id ℝ (Chart ℝ b n) := by
  have hj := cf31A8Corner_fderivExtensionUnique31 C O hO
    (u ∘ t) id (hu.comp ht hmap) contDiff_id.contDiffOn hi hy
  have hdt := ((ht.contDiffAt (hO.mem_nhds hy.1)).differentiableAt le_rfl).hasFDerivAt
  have hdu := ((hu.contDiffAt (hP.mem_nhds (hmap hy.1))).differentiableAt le_rfl).hasFDerivAt
  exact ((hdu.comp y hdt).fderiv).symm.trans (hj.trans (hasFDerivAt_id y).fderiv)

theorem cf31OriginalA8_cornerTransitionDet_ne31
    (C : Finset (Slot b n)) (O P : Set (Chart ℝ b n)) (hO : IsOpen O) (hP : IsOpen P)
    (t u : Chart ℝ b n → Chart ℝ b n)
    (ht : ContDiffOn ℝ 1 t O) (hu : ContDiffOn ℝ 1 u P) (hmap : Set.MapsTo t O P)
    (hi : Set.EqOn (u ∘ t) id (O ∩ cf31A8CornerStrict C))
    (y : Chart ℝ b n) (hy : y ∈ O ∩ cf31A8CornerSector C) :
    (fderiv ℝ t y).det ≠ 0 := by
  have hj := cf31OriginalA8_cornerTransitionLeftJet31 C O P hO hP t u ht hu hmap hi y hy
  have e := congrArg (fun L : Chart ℝ b n →L[ℝ] Chart ℝ b n => L.det) hj
  change LinearMap.det
      ((fderiv ℝ u (t y) : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n).comp
        (fderiv ℝ t y : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n)) =
    LinearMap.det (LinearMap.id : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n) at e
  rw [LinearMap.det_comp, LinearMap.det_id] at e
  intro h0
  change LinearMap.det (fderiv ℝ t y : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n) = 0 at h0
  rw [h0, mul_zero] at e
  exact zero_ne_one e

#print axioms cf31OriginalA8_cornerTransitionLeftJet31
#print axioms cf31OriginalA8_cornerTransitionDet_ne31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
