import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2JointClosedCollarDensity31

/-! The actual all-retained S₂ family on the native joint collar
lands in the original ordered ARRTW range closure. Its restriction
to strictly positive scale is the actual open tuple. Continuity of
that same product and literal inward density give the boundary
membership without any compact chart, local inverse or Stokes law. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialJointEllipsoidProduct_continuous31 :
    Continuous (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll) := by
  apply continuous_pi
  intro S
  unfold cf31ARRTWEllipsoidTopology31
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  change Continuous (fun z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll =>
    (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z S).val j)
  simp only [cf31A5AllAerialJointEllipsoidProduct_at31]
  exact continuousOn_iff_continuous_restrict.mp
    (cf31A5AllAerialJointRetainedCoordinates_contDiffOn31 (k:=1) F h ha y hAll S j).continuousOn

def cf31A5AllAerialJointCommonClosedCollar31 : Set (CF31A5PositiveAmbient31 F) :=
  cf31A5AllAerialMixedCommonOpen31 F h ha y hAll ∩ {z | 0 ≤ z.2}

theorem cf31A5AllAerialJointCommonClosedCollar_zero31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    (x.val,0) ∈ cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll :=
  ⟨cf31A5AllAerialMixedCommonOpen_zero31 F h ha y hAll x,show (0:ℝ) ≤ 0 from le_rfl⟩

def cf31A5AllAerialJointCommonForgetNormalBound31
    (z : cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll) :
    cf31A5AllAerialMixedCommonOpen31 F h ha y hAll :=
  ⟨z.val,z.property.1⟩

private theorem cf31A5AllAerialJointCommonForgetNormalBound_continuous31 :
    Continuous (cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll) :=
  continuous_subtype_val.subtype_mk (fun z => z.property.1)

theorem cf31A5AllAerialJointEllipsoidProduct_memClosure31
    (z : cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll) :
    cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll
      (cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll z) ∈
      cf31ARRTWOpenEllipsoidClosure31 b m := by
  let O := cf31A5AllAerialMixedCommonOpen31 F h ha y hAll
  let E := cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll
  let D : Set E := {z | 0 < z.val.2}
  let τ : E → CF31ARRTWEllipsoidProduct31 b m :=
    cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll ∘
      cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll
  let H : Set E := τ ⁻¹' cf31ARRTWOpenEllipsoidClosure31 b m
  have hτ : Continuous τ :=
    (cf31A5AllAerialJointEllipsoidProduct_continuous31 F h ha y hAll).comp
      (cf31A5AllAerialJointCommonForgetNormalBound_continuous31 F h ha y hAll)
  have hH : IsClosed H := isClosed_closure.preimage hτ
  have hD : D ⊆ H := by
    intro u hu
    change τ u ∈ cf31ARRTWOpenEllipsoidClosure31 b m
    apply subset_closure
    obtain ⟨U,hU⟩ := cf31A5AllAerialJointEllipsoidProduct_inward31 F h ha y hAll
      (cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll u) hu
    exact ⟨U,hU.symm⟩
  have hDense : closure D = Set.univ := cf31A5JointAmbient_inwardDense31 F O
    (cf31A5AllAerialMixedCommonOpen_isOpen31 F h ha y hAll)
  have hz : z ∈ closure D := by
    rw [hDense]
    exact Set.mem_univ z
  exact closure_minimal hD hH hz

/-- The joint native collar reaches the same range closure even at
zero scale; its all-retained factors keep the exact product reads. -/
def cf31A5AllAerialJointEllipsoidClosure31
    (z : cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll) :
    cf31ARRTWOpenEllipsoidClosure31 b m :=
  ⟨cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll
    (cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll z),
    cf31A5AllAerialJointEllipsoidProduct_memClosure31 F h ha y hAll z⟩

theorem cf31A5AllAerialJointEllipsoidClosure_continuous31 :
    Continuous (cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll) :=
  continuous_induced_rng.mpr
    ((cf31A5AllAerialJointEllipsoidProduct_continuous31 F h ha y hAll).comp
      (cf31A5AllAerialJointCommonForgetNormalBound_continuous31 F h ha y hAll))

theorem cf31A5AllAerialJointEllipsoidClosure_at31
    (z : cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll)
    (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    ((cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll z).val S).val j =
      cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val j := rfl

#print axioms cf31A5AllAerialJointEllipsoidProduct_continuous31
#print axioms cf31A5AllAerialJointEllipsoidProduct_memClosure31
#print axioms cf31A5AllAerialJointEllipsoidClosure_continuous31
#print axioms cf31A5AllAerialJointEllipsoidClosure_at31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
