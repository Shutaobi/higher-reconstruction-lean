import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialMixedCommonOpen31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoidSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientMixedShape31

/-! Every original retained coordinate on the same native positive
moment/gap neighborhood. A wholly internal subset is normalized
before collapsing its outer scale, using only its genuine inner
labels. A mixed subset keeps the same surviving ambient raw scale.
This is a coordinatewise smooth family, not an atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialMixedCommonOpen_innerMem31
    (z : CF31A5PositiveAmbient31 F)
    (hz : z ∈ cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    z.1 ∈ actualRealChartDomain31 (F.aerials.card-1) F.grounds.card := by
  have hg : z ∈ cf31A5JointAmbientGapOpen31 F h ha y := hz.1
  obtain ⟨u,_hu,rfl⟩ := hg
  exact u.property

def cf31A5AllAerialJointRetainedCoordinates31 (S : CF31ARRTWRetainedSubset31 b m)
    (z : CF31A5PositiveAmbient31 F) (j : ↥S.val) : ℝ × ℝ :=
  if hS : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i then
    cf31ARRTWClusterShape31 (Finset.univ : Finset ↥S.val)
      (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z.1) j
  else cf31ARRTWClusterShape31 S.val
    (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z) j.val

theorem cf31A5AllAerialJointRetainedCoordinates_contDiffOn31 {k : WithTop ℕ∞}
    (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    ContDiffOn ℝ k (fun z => cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z j)
      (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) := by
  by_cases hS : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i
  · simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_pos hS]
    have hf := (cf31A5AllAerialAmbientInnerEllipsoid_contDiffOn31 (k:=k)
      F h ha hAll S hS).2.2 j
    exact hf.comp
      (contDiff_fst.contDiffOn : ContDiffOn ℝ k
        (Prod.fst : CF31A5PositiveAmbient31 F → CF31A5InnerAmbient31 F)
        (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll))
      (fun z hz => cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z hz)
  · simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_neg hS]
    exact (cf31A5AllAerialAmbientMixedShape_contDiffOn31 (k:=k) F h ha y hAll S j).mono
      (fun _ hz => Set.mem_iInter.mp hz.2
        (⟨S,hS⟩ : CF31A5AllAerialMixedRetained31 F))

#print axioms cf31A5AllAerialMixedCommonOpen_innerMem31
#print axioms cf31A5AllAerialJointRetainedCoordinates_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
