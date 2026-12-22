import HigherReconstruction.DiagonalSection31CFOriginalA5S2JointClosedCollarGaps31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientMixedRadiusGerm31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialRetainedClassify31

/-! A single canonical ambient open set for the exact original gaps
and all genuinely mixed retained ellipsoid radii at an all-aerial
S₂ face. The finite intersection runs over the native retained
subsets with an original outside ground. Wholly internal subsets
do not divide by the collapsing raw radius. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))

abbrev CF31A5AllAerialMixedRetained31 :=
  {S : CF31ARRTWRetainedSubset31 b m //
    ¬ ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i}

private theorem cf31A5AllAerialAmbientMixedMoment_zero_pos31
    (hAll : F.aerials = Finset.univ)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card)
    (S : CF31A5AllAerialMixedRetained31 F) :
    0 < cf31ARRTWClusterMoment31 S.val.val
      (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll (x.val,0)) := by
  let X := cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x
  have he : cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll (x.val,0) =
      cf31A5AllAerialRawDoubledCollar31 F h X y 0 :=
    funext (cf31A5AllAerialAmbientRawDoubled_actual31 F h ha y hAll x 0)
  obtain ⟨i,hi,j,hj⟩ :=
    (cf31A5AllAerialRetainedSubset_classify31 F h y hAll S.val).resolve_left S.property
  apply Real.sqrt_pos.mp
  change 0 < cf31ARRTWClusterRadius31 S.val.val
    (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll (x.val,0))
  rw [he]
  exact cf31A5AllAerialRawDoubledCollar_zeroMixedRadius31 F h X y hAll S.val i hi j hj

/-- The chosen normalization is unchanged. This is the original open
gap set intersected with positivity of the actual squared radius
for every mixed native retained subset at once. -/
def cf31A5AllAerialMixedCommonOpen31 (hAll : F.aerials = Finset.univ) :
    Set (CF31A5PositiveAmbient31 F) :=
  cf31A5JointAmbientGapOpen31 F h ha y ∩
    ⋂ S : CF31A5AllAerialMixedRetained31 F,
      {z | 0 < cf31ARRTWClusterMoment31 S.val.val
        (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)}

theorem cf31A5AllAerialMixedCommonOpen_isOpen31 (hAll : F.aerials = Finset.univ) :
    IsOpen (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) := by
  refine (cf31A5JointAmbientGapOpen_isOpen31 F h ha y).inter
    (isOpen_iInter_of_finite (fun S => ?_))
  have hM : Continuous (fun z : CF31A5PositiveAmbient31 F =>
      cf31ARRTWClusterMoment31 S.val.val
        (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)) :=
    (cf31A5AllAerialAmbientMixedMoment_contDiff31 (k:=1) F h ha y hAll S.val).continuous
  exact isOpen_Ioi.preimage hM

theorem cf31A5AllAerialMixedCommonOpen_zero31 (hAll : F.aerials = Finset.univ)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    (x.val,0) ∈ cf31A5AllAerialMixedCommonOpen31 F h ha y hAll := by
  exact ⟨cf31A5JointAmbientGapOpen_zero31 F h ha y x,Set.mem_iInter.mpr (fun S =>
    cf31A5AllAerialAmbientMixedMoment_zero_pos31 F h ha y hAll x S)⟩

theorem cf31A5AllAerialMixedCommonOpen_radius31 {k : WithTop ℕ∞}
    (hAll : F.aerials = Finset.univ) (S : CF31A5AllAerialMixedRetained31 F) :
    let O := cf31A5AllAerialMixedCommonOpen31 F h ha y hAll
    let R (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterRadius31 S.val.val
      (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)
    (∀ z ∈ O, 0 < R z) ∧ ContDiffOn ℝ k R O := by
  intro O R
  let M (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterMoment31 S.val.val
    (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)
  have hM : ContDiff ℝ k M := cf31A5AllAerialAmbientMixedMoment_contDiff31 F h ha y hAll S.val
  have hp (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) : 0 < M z :=
    Set.mem_iInter.mp hz.2 S
  exact ⟨fun z hz => Real.sqrt_pos.mpr (hp z hz),
    hM.contDiffOn.sqrt (fun z hz => (hp z hz).ne')⟩

theorem cf31A5AllAerialMixedCommonOpen_inwardRead31 (hAll : F.aerials = Finset.univ)
    (z : CF31A5PositiveAmbient31 F) (hz : z ∈ cf31A5AllAerialMixedCommonOpen31 F h ha y hAll)
    (hr : 0 < z.2) :
    ∃ hp : z ∈ cf31A5PositiveAmbientBasic31 F,
      cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y ⟨z,hp⟩) :=
  cf31A5JointAmbientGapOpen_inwardRead31 F h ha y z hz.1 hr

#print axioms cf31A5AllAerialMixedCommonOpen_isOpen31
#print axioms cf31A5AllAerialMixedCommonOpen_zero31
#print axioms cf31A5AllAerialMixedCommonOpen_radius31
#print axioms cf31A5AllAerialMixedCommonOpen_inwardRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
