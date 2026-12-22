import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedCommonOpen31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInnerFactor31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseContinuous31
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual ARRTW r_B coordinate of the original one-node S₂ collar
has positive inward derivative in the same first-aerial normalization.
The exterior orientation therefore uses the negative vector once.
This is at r=0, not the positive-chart 1/r² Jacobian on the boundary. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

/-- The normal in the whole-parent moment-one gauge, i.e. the same
r*R_B/R_A in cf31A5AllAerialUnqualifiedPublishedGraft_openRead31. -/
def cf31A5AllAerialUnqualifiedPublishedNormal31
    (x : CF31A5InnerAmbient31 F) (r : ℝ) : ℝ :=
  let B := cf31A5AllAerialInnerBlock31 F
  let RB := cf31ARRTWClusterRadius31 Finset.univ
    (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll B
      (cf31A5AllAerialInnerBlock_inside31 F) x)
  let RA := cf31ARRTWClusterRadius31 (cf31A5AllAerialFullRetained31 b m).val
    (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (x,r))
  r*RB/RA

theorem cf31A5AllAerialUnqualifiedPublishedNormal_hasDerivAt_zero31
    (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds})
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    let B := cf31A5AllAerialInnerBlock31 F
    let A := cf31A5AllAerialFullRetained31 b m
    let RB := cf31ARRTWClusterRadius31 Finset.univ
      (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll B
        (cf31A5AllAerialInnerBlock_inside31 F) x.val)
    let RA (r : ℝ) := cf31ARRTWClusterRadius31 A.val
      (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (x.val,r))
    HasDerivAt (cf31A5AllAerialUnqualifiedPublishedNormal31 F ha hAll x.val)
      (RB/RA 0) 0 ∧ 0 < RB/RA 0 := by
  intro B A RB RA
  have hB : 0 < RB := cf31A5AllAerialUnqualifiedInnerRadius_pos31 F ha hAll B
    (cf31A5AllAerialInnerBlock_inside31 F) x.val x.property
  have hmix : ¬ ∀ i ∈ A.val, cf31A5AllAerialCollarClusterLabel31 F i := by
    intro h
    exact j.property (h (.inr (.inr j.val)) (Finset.mem_univ _))
  let O := cf31A5AllAerialUnqualifiedMixedPositiveMoment31 F ha hAll A
  have hO : IsOpen O := cf31A5AllAerialUnqualifiedMixedPositiveMoment_isOpen31 F ha hAll A
  have h0 : (x.val,(0:ℝ)) ∈ O := by
    have hz := cf31A5AllAerialUnqualifiedCommonOpen_zero31 F ha hAll hTwo x
    exact Set.mem_iInter.mp hz.2 (⟨A,hmix⟩ : CF31A5AllAerialMixedRetained31 F)
  have hA : 0 < RA 0 := Real.sqrt_pos.mpr
    (show 0 < cf31ARRTWClusterMoment31 A.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll
      (x.val,(0:ℝ))) from h0)
  let γ : ℝ → CF31A5PositiveAmbient31 F := fun r => (x.val,r)
  have hγ : ContDiff ℝ 1 γ := contDiff_const.prodMk contDiff_id
  have hC := (cf31A5AllAerialUnqualifiedMixedRadius_contDiffOn31 (k:=1) F ha hAll A).contDiffAt
    (hO.mem_nhds h0)
  have hRA : ContDiffAt ℝ 1 RA 0 := hC.comp 0 hγ.contDiffAt
  have hD : DifferentiableAt ℝ RA 0 := hRA.differentiableAt (by decide)
  have hU : HasDerivAt (fun r : ℝ => r*RB) RB 0 := by
    simpa only [one_mul] using (hasDerivAt_id (0:ℝ)).mul_const RB
  have hd : HasDerivAt (fun r : ℝ => r*RB/RA r)
      ((RB*RA 0 - (0:ℝ)*RB*deriv RA 0)/(RA 0)^2) 0 :=
    hU.div hD.hasDerivAt hA.ne'
  have he : (RB*RA 0 - (0:ℝ)*RB*deriv RA 0)/(RA 0)^2 = RB/RA 0 := by
    field_simp [hA.ne'] <;> ring
  refine ⟨?_,div_pos hB hA⟩
  change HasDerivAt (fun r : ℝ => r*RB/RA r) (RB/RA 0) 0
  exact he ▸ hd

#print axioms cf31A5AllAerialUnqualifiedPublishedNormal_hasDerivAt_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
