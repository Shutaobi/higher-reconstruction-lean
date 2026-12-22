import HigherReconstruction.DiagonalSection31CFOriginalA5GroundPairCoordinates31
import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-! No distinctness failure at ρ=0 makes the same one-aerial/one-ground
harmonic phase singular: its two radii are positive from the original
aerial height. Consequently the two precisely labelled corner phase
values are determined by their positive-scale restrictions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology

variable {b n : ℕ}

private theorem cf31A5PairRadius_pos31 (u v : ℝ) (hv : v ≠ 0) :
    0 < radius (u,v) := by
  change 0 < u*u + v*v
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg u) (mul_self_pos.mpr hv)

private theorem cf31A5UnitPhase_contDiffAt31 (u : ℝ × ℝ) (hu : 0 < radius u) :
    ContDiffAt ℝ ⊤ cf31UnitPhase u := by
  have ha : ContDiff ℝ ⊤ (radius : ℝ × ℝ → ℝ) :=
    (contDiff_fst.mul contDiff_fst).add (contDiff_snd.mul contDiff_snd)
  have hb : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.sqrt (radius p)) u :=
    ha.contDiffAt.sqrt (ne_of_gt hu)
  have hn : Real.sqrt (radius u) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu)
  exact (ContDiffAt.div contDiff_fst.contDiffAt hb hn).prodMk
    (ContDiffAt.div contDiff_snd.contDiffAt hb hn)

private theorem cf31A5Bar_contDiff31 : ContDiff ℝ ⊤ (bar : ℝ × ℝ → ℝ × ℝ) :=
  contDiff_fst.prodMk contDiff_snd.neg

private theorem cf31A5PhaseMul_contDiffAt31 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A B : E → ℝ × ℝ} (hA : ContDiffAt ℝ ⊤ A x) (hB : ContDiffAt ℝ ⊤ B x) :
    ContDiffAt ℝ ⊤ (fun y => cf31PhaseMul (A y) (B y)) x := by
  have A₁ : ContDiffAt ℝ ⊤ (fun y => (A y).1) x := contDiff_fst.contDiffAt.comp x hA
  have A₂ : ContDiffAt ℝ ⊤ (fun y => (A y).2) x := contDiff_snd.contDiffAt.comp x hA
  have B₁ : ContDiffAt ℝ ⊤ (fun y => (B y).1) x := contDiff_fst.contDiffAt.comp x hB
  have B₂ : ContDiffAt ℝ ⊤ (fun y => (B y).2) x := contDiff_snd.contDiffAt.comp x hB
  exact ((A₁.mul B₁).sub (A₂.mul B₂)).prodMk ((A₂.mul B₁).add (A₁.mul B₂))

theorem cf31A5GroundPairRadiusStratum_contDiffAt31
    (l : Fin n) (x : Chart ℝ b n) (p : Fin (b+1)) (k : Fin (n+1))
    (hp : 0 < (aerial x p).2) :
    ContDiffAt ℝ ⊤ (fun ρ : ℝ =>
      cf31HarmonicPairPhase (aerial x p) ((cf31A5GroundPairExpand l x ρ) (.inr k), 0)) 0 := by
  let A := aerial x p
  let q (ρ : ℝ) : ℝ := (cf31A5GroundPairExpand l x ρ) (.inr k)
  have hq : ContDiff ℝ ⊤ q := by
    by_cases hk : k = l.succ
    · have he : q = fun ρ => x (.inr l) + ρ := by
        funext ρ
        change (if k = l.succ then x (.inr l) + ρ else x (.inr (l.predAbove k))) = _
        exact if_pos hk
      rw [he]
      exact contDiff_const.add contDiff_id
    · have he : q = fun _ => x (.inr (l.predAbove k)) := by
        funext ρ
        change (if k = l.succ then x (.inr l) + ρ else x (.inr (l.predAbove k))) = _
        exact if_neg hk
      rw [he]
      exact contDiff_const
  let P (ρ : ℝ) : ℝ × ℝ := A - (q ρ, 0)
  let Q (ρ : ℝ) : ℝ × ℝ := bar A - (q ρ, 0)
  have hPa : ContDiff ℝ ⊤ P := contDiff_const.sub (hq.prodMk contDiff_const)
  have hQa : ContDiff ℝ ⊤ Q := contDiff_const.sub (hq.prodMk contDiff_const)
  have hP : 0 < radius (P 0) := by
    change 0 < radius (A.1 - q 0, A.2 - 0)
    rw [sub_zero]
    exact cf31A5PairRadius_pos31 _ _ (ne_of_gt hp)
  have hQ : 0 < radius (Q 0) := by
    change 0 < radius (A.1 - q 0, -A.2 - 0)
    rw [sub_zero]
    exact cf31A5PairRadius_pos31 _ _ (neg_ne_zero.mpr (ne_of_gt hp))
  have hd := (cf31A5UnitPhase_contDiffAt31 (P 0) hP).comp (0 : ℝ) hPa.contDiffAt
  have hr := (cf31A5UnitPhase_contDiffAt31 (Q 0) hQ).comp (0 : ℝ) hQa.contDiffAt
  exact cf31A5PhaseMul_contDiffAt31 hd (cf31A5Bar_contDiff31.contDiffAt.comp (0 : ℝ) hr)

def cf31A5GroundPairOriginalPhase (l : Fin n) (p : Fin (b+1)) (k : Fin (n+1))
    (z : Chart ℝ b n × ℝ) : ℝ × ℝ :=
  cf31HarmonicPairPhase (aerial z.1 p) ((cf31A5GroundPairExpand l z.1 z.2) (.inr k), 0)

theorem cf31A5GroundPairPhaseExtension_zero31
    (l : Fin n) (p : Fin (b+1)) (k : Fin (n+1)) (x : OpenChart ℝ b n)
    (Θ : Chart ℝ b n × ℝ → ℝ × ℝ)
    (hΘ : ContinuousWithinAt (fun ρ => Θ (x.val, ρ)) (Set.Ioi (0 : ℝ)) 0)
    (hinterior : (fun ρ => Θ (x.val, ρ)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ρ => cf31A5GroundPairOriginalPhase l p k (x.val, ρ))) :
    Θ (x.val, (0 : ℝ)) = cf31A5GroundPairOriginalPhase l p k (x.val, 0) := by
  have hraw : ContinuousAt (fun ρ => cf31A5GroundPairOriginalPhase l p k (x.val, ρ)) 0 :=
    (cf31A5GroundPairRadiusStratum_contDiffAt31 l x.val p k (x.property.1 p)).continuousAt
  haveI : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
  exact tendsto_nhds_unique_of_eventuallyEq hΘ hraw.continuousWithinAt hinterior

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairRadiusStratum_contDiffAt31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairPhaseExtension_zero31
