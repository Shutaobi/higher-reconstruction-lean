import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientSmoothInverse31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseOpen31

/-! Smooth overlaps of the original all-aerial S₂ native local
charts. Both charts use the same labelled retained product; their
inner and outsider slot choices may differ. The overlap is read by
the second actual inverse applied to the first actual forward
formula. It has an ordinary smooth ambient extension even at
radius zero, not merely a continuous map on the closure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m}
variable (F : RealFace G) (h : F.Clean) (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ)) (haAll : F.aerials = Finset.univ)
variable (F' : RealFace G) (ha' : 0 < F'.aerials.card)

def cf31A5AllAerialAmbientOverlapDomain31 (j : {j : Fin m // j ∉ F'.grounds}) :
    Set (CF31A5PositiveAmbient31 F) :=
  cf31A5AllAerialMixedCommonOpen31 F h ha y haAll ∩
    (cf31A5AllAerialAmbientForward31 F h ha y haAll) ⁻¹'
      (cf31A5AllAerialAmbientInverseDenominators31 F' ha' j)

theorem cf31A5AllAerialAmbientOverlapDomain_isOpen31
    (j : {j : Fin m // j ∉ F'.grounds}) :
    IsOpen (cf31A5AllAerialAmbientOverlapDomain31 F h ha y haAll F' ha' j) :=
  (cf31A5AllAerialAmbientForward_contDiffOn31 (k:=1) F h ha y haAll).continuousOn.isOpen_inter_preimage
    (cf31A5AllAerialMixedCommonOpen_isOpen31 F h ha y haAll)
    (cf31A5AllAerialAmbientInverseDenominators_isOpen31 F' ha' j)

def cf31A5AllAerialAmbientOverlap31 (j : {j : Fin m // j ∉ F'.grounds}) :
    CF31A5PositiveAmbient31 F → CF31A5PositiveAmbient31 F' :=
  cf31A5AllAerialAmbientInverse31 F' ha' j ∘ cf31A5AllAerialAmbientForward31 F h ha y haAll

theorem cf31A5AllAerialAmbientOverlap_contDiffOn31 {k : WithTop ℕ∞}
    (j : {j : Fin m // j ∉ F'.grounds}) :
    ContDiffOn ℝ k (cf31A5AllAerialAmbientOverlap31 F h ha y haAll F' ha' j)
      (cf31A5AllAerialAmbientOverlapDomain31 F h ha y haAll F' ha' j) := by
  exact (cf31A5AllAerialAmbientInverse_contDiffOn31 F' ha' j).comp
    ((cf31A5AllAerialAmbientForward_contDiffOn31 F h ha y haAll).mono Set.inter_subset_left)
    (fun _ hz => hz.2)

theorem cf31A5AllAerialAmbientOverlap_read31
    (j : {j : Fin m // j ∉ F'.grounds})
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y haAll) :
    cf31A5AllAerialAmbientOverlap31 F h ha y haAll F' ha' j z.val =
      cf31A5AllAerialJointInverseCoordinates31 F' ha' j
        (cf31A5AllAerialJointEllipsoidProduct31 F h ha y haAll z) := by
  change cf31A5AllAerialAmbientInverse31 F' ha' j (cf31A5AllAerialAmbientForward31 F h ha y haAll z.val) = _
  rw [cf31A5AllAerialAmbientForward_read31 F h ha y haAll z]
  exact cf31A5AllAerialAmbientInverse_read31 F' ha' j _

theorem cf31A5AllAerialAmbientOverlap_containsActual31
    (h' : F'.Clean) (y' : (cfRealNearOuter31 F' h').X (K:=ℝ))
    (haAll' : F'.aerials = Finset.univ) (j : {j : Fin m // j ∉ F'.grounds})
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y haAll)
    (hz : cf31A5AllAerialJointEllipsoidProduct31 F h ha y haAll z ∈
      cf31A5AllAerialJointInverseOpen31 F' h' ha' y' haAll' j) :
    z.val ∈ cf31A5AllAerialAmbientOverlapDomain31 F h ha y haAll F' ha' j := by
  refine ⟨z.property,?_⟩
  change cf31A5AllAerialAmbientForward31 F h ha y haAll z.val ∈
    cf31A5AllAerialAmbientInverseDenominators31 F' ha' j
  rw [cf31A5AllAerialAmbientForward_read31 F h ha y haAll z]
  exact (cf31A5AllAerialAmbientInverse_denominatorsRead31 F' ha' j _).2
    (cf31A5AllAerialInverseSignRegion_subsetDenominators31 F' ha' j hz.1)

#print axioms cf31A5AllAerialAmbientOverlapDomain_isOpen31
#print axioms cf31A5AllAerialAmbientOverlap_contDiffOn31
#print axioms cf31A5AllAerialAmbientOverlap_read31
#print axioms cf31A5AllAerialAmbientOverlap_containsActual31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
