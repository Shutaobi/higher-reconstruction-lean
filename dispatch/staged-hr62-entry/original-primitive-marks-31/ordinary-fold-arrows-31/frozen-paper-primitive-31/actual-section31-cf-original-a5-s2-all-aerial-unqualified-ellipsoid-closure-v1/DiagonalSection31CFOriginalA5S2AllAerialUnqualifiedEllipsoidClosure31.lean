import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2JointClosedCollarDensity31

/-! The original no-Clean collar lands in the same ordered ellipsoid
closure. Continuity and inward density act at fixed inner coordinates;
the all-retained factor family is not replaced or chosen. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialUnqualifiedEllipsoidProduct_continuous31 :
    Continuous (cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll) := by
  apply continuous_pi
  intro S
  unfold cf31ARRTWEllipsoidTopology31
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  change Continuous (fun z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll =>
    (cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll z S).val j)
  simp only [cf31A5AllAerialUnqualifiedEllipsoidProduct_at31]
  exact continuousOn_iff_continuous_restrict.mp
    (cf31A5AllAerialUnqualifiedRetainedCoordinates_contDiffOn31 (k:=1) F ha hAll S j).continuousOn

def cf31A5AllAerialUnqualifiedCommonClosedCollar31 : Set (CF31A5PositiveAmbient31 F) :=
  cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll ∩ {z | 0 ≤ z.2}

theorem cf31A5AllAerialUnqualifiedCommonClosedCollar_zero31
    (hTwo : m-F.grounds.card+1 = 2)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    (x.val,0) ∈ cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll :=
  ⟨cf31A5AllAerialUnqualifiedCommonOpen_zero31 F ha hAll hTwo x,show (0:ℝ) ≤ 0 from le_rfl⟩

def cf31A5AllAerialUnqualifiedCommonForgetNormalBound31
    (z : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll) :
    cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll :=
  ⟨z.val,z.property.1⟩

private theorem cf31A5AllAerialUnqualifiedCommonForgetNormalBound_continuous31 :
    Continuous (cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll) :=
  continuous_subtype_val.subtype_mk (fun z => z.property.1)

theorem cf31A5AllAerialUnqualifiedEllipsoidProduct_memClosure31
    (z : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll) :
    cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll
      (cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll z) ∈
      cf31ARRTWOpenEllipsoidClosure31 b m := by
  let O := cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll
  let E := cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll
  let D : Set E := {z | 0 < z.val.2}
  let τ : E → CF31ARRTWEllipsoidProduct31 b m :=
    cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll ∘
      cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll
  let H : Set E := τ ⁻¹' cf31ARRTWOpenEllipsoidClosure31 b m
  have hτ : Continuous τ :=
    (cf31A5AllAerialUnqualifiedEllipsoidProduct_continuous31 F ha hAll).comp
      (cf31A5AllAerialUnqualifiedCommonForgetNormalBound_continuous31 F ha hAll)
  have hH : IsClosed H := isClosed_closure.preimage hτ
  have hD : D ⊆ H := by
    intro u hu
    change τ u ∈ cf31ARRTWOpenEllipsoidClosure31 b m
    apply subset_closure
    let q := cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll u
    let U := cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll ⟨q.val,q.property.1⟩ hu
    exact ⟨U,(cf31A5AllAerialUnqualifiedEllipsoidProduct_inward31 F ha hAll q hu).symm⟩
  have hDense : closure D = Set.univ := cf31A5JointAmbient_inwardDense31 F O
    (cf31A5AllAerialUnqualifiedCommonOpen_isOpen31 F ha hAll)
  have hz : z ∈ closure D := by
    rw [hDense]
    exact Set.mem_univ z
  exact closure_minimal hD hH hz

/-- The joint native collar reaches the same range closure even at
zero scale; its all-retained factors keep the exact product reads. -/
def cf31A5AllAerialUnqualifiedEllipsoidClosure31
    (z : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll) :
    cf31ARRTWOpenEllipsoidClosure31 b m :=
  ⟨cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll
    (cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll z),
    cf31A5AllAerialUnqualifiedEllipsoidProduct_memClosure31 F ha hAll z⟩

theorem cf31A5AllAerialUnqualifiedEllipsoidClosure_continuous31 :
    Continuous (cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll) :=
  continuous_induced_rng.mpr
    ((cf31A5AllAerialUnqualifiedEllipsoidProduct_continuous31 F ha hAll).comp
      (cf31A5AllAerialUnqualifiedCommonForgetNormalBound_continuous31 F ha hAll))

theorem cf31A5AllAerialUnqualifiedEllipsoidClosure_at31
    (z : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll)
    (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    ((cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll z).val S).val j =
      cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val j := rfl

#print axioms cf31A5AllAerialUnqualifiedEllipsoidProduct_continuous31
#print axioms cf31A5AllAerialUnqualifiedEllipsoidProduct_memClosure31
#print axioms cf31A5AllAerialUnqualifiedEllipsoidClosure_continuous31
#print axioms cf31A5AllAerialUnqualifiedEllipsoidClosure_at31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
