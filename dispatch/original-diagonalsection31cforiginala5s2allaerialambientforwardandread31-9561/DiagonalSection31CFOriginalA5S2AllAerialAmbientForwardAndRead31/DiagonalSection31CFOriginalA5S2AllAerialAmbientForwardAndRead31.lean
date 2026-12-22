import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseContinuous31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointEllipsoidProduct31

/-! Use the free ambient coordinates underlying the native retained
ellipsoids for differentiation, not a differentiable structure on
their subtype or closure. The forward map is the literal family of
original normalized coordinates. The inverse uses exactly its old
two-factor rational read, with no extension chosen on the boundary. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

abbrev CF31A5AllAerialRetainedAmbient31 (b m : ℕ) :=
  (S : CF31ARRTWRetainedSubset31 b m) → ↥S.val → ℝ × ℝ

def cf31A5AllAerialForgetEllipsoidConstraints31 (w : CF31ARRTWEllipsoidProduct31 b m) :
    CF31A5AllAerialRetainedAmbient31 b m :=
  fun S => (w S).val

abbrev cf31A5AllAerialAmbientInverseHeight31 (w : CF31A5AllAerialRetainedAmbient31 b m) : ℝ :=
  (w (cf31A5AllAerialInnerBlock31 F) (cf31A5AllAerialInnerBlockFirst31 F ha)).2

abbrev cf31A5AllAerialAmbientInverseFullHeight31 (w : CF31A5AllAerialRetainedAmbient31 b m) : ℝ :=
  (w (cf31A5AllAerialFullRetained31 b m) (cf31A5AllAerialFullFirst31 b m)).2

abbrev cf31A5AllAerialAmbientInverseFullGap31 (j : Fin m) (w : CF31A5AllAerialRetainedAmbient31 b m) :
    ℝ :=
  (w (cf31A5AllAerialFullRetained31 b m) (cf31A5AllAerialFullOutside31 (b:=b) j)).1 -
    (w (cf31A5AllAerialFullRetained31 b m) (cf31A5AllAerialFullFirst31 b m)).1

def cf31A5AllAerialAmbientInverseDenominators31 (j : {j : Fin m // j ∉ F.grounds}) :
    Set (CF31A5AllAerialRetainedAmbient31 b m) :=
  {w | cf31A5AllAerialAmbientInverseHeight31 F ha w ≠ 0 ∧
    cf31A5AllAerialAmbientInverseFullGap31 (b:=b) j.val w ≠ 0}

def cf31A5AllAerialAmbientInverse31 (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31A5AllAerialRetainedAmbient31 b m) : CF31A5PositiveAmbient31 F :=
  (cf31A5AllAerialInnerBlockRead31 F ha (w (cf31A5AllAerialInnerBlock31 F)),
    (-1:ℝ)^F.before * (cf31A5AllAerialAmbientInverseFullHeight31 w /
      cf31A5AllAerialAmbientInverseFullGap31 j.val w))

theorem cf31A5AllAerialAmbientInverse_read31 (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31ARRTWEllipsoidProduct31 b m) :
    cf31A5AllAerialAmbientInverse31 F ha j (cf31A5AllAerialForgetEllipsoidConstraints31 w) =
      cf31A5AllAerialJointInverseCoordinates31 F ha j w := rfl

theorem cf31A5AllAerialAmbientInverse_denominatorsRead31 (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31ARRTWEllipsoidProduct31 b m) :
    cf31A5AllAerialForgetEllipsoidConstraints31 w ∈ cf31A5AllAerialAmbientInverseDenominators31 F ha j ↔
      w ∈ cf31A5AllAerialInverseDenominators31 F ha j := Iff.rfl

def cf31A5AllAerialAmbientForward31 (z : CF31A5PositiveAmbient31 F) :
    CF31A5AllAerialRetainedAmbient31 b m :=
  fun S j => cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z j

theorem cf31A5AllAerialAmbientForward_read31 (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    cf31A5AllAerialAmbientForward31 F h ha y hAll z.val =
      cf31A5AllAerialForgetEllipsoidConstraints31
        (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z) := by
  funext S j
  exact (cf31A5AllAerialJointEllipsoidProduct_at31 F h ha y hAll z S j).symm

theorem cf31A5AllAerialAmbientForward_contDiffOn31 {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (cf31A5AllAerialAmbientForward31 F h ha y hAll)
      (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) := by
  apply contDiffOn_pi.mpr
  intro S
  apply contDiffOn_pi.mpr
  intro j
  exact cf31A5AllAerialJointRetainedCoordinates_contDiffOn31 F h ha y hAll S j

#print axioms cf31A5AllAerialAmbientInverse_read31
#print axioms cf31A5AllAerialAmbientInverse_denominatorsRead31
#print axioms cf31A5AllAerialAmbientForward_read31
#print axioms cf31A5AllAerialAmbientForward_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
