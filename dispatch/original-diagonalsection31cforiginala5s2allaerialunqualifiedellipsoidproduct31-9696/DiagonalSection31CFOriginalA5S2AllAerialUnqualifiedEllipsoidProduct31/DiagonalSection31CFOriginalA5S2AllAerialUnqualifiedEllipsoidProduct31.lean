import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedCommonOpen31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInnerFactor31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInnerAffine31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenEllipsoidRawRead31

/-! The literal retained ellipsoids of the graph-independent original
3051 collar. The inward tuple is exactly the original ordered
all-subset embedding. No target range assertion is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped BigOperators Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)


def cf31A5AllAerialUnqualifiedRetainedCoordinates31 (S : CF31ARRTWRetainedSubset31 b m)
    (z : CF31A5PositiveAmbient31 F) (i : ↥S.val) : ℝ × ℝ :=
  if hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j then
    cf31ARRTWClusterShape31 Finset.univ (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z.1) i
  else cf31ARRTWClusterShape31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z) i.val

theorem cf31A5AllAerialUnqualifiedRetainedCoordinates_contDiffOn31 {k : WithTop ℕ∞}
    (S : CF31ARRTWRetainedSubset31 b m) (i : ↥S.val) :
    ContDiffOn ℝ k (fun z => cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z i)
      (cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) := by
  by_cases hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j
  · simp only [cf31A5AllAerialUnqualifiedRetainedCoordinates31,dif_pos hS]
    have hf := (cf31A5AllAerialUnqualifiedInnerEllipsoid_contDiffOn31 (k:=k) F ha hAll S hS).2.2 i
    exact hf.comp contDiff_fst.contDiffOn (fun _ hz => hz.1.1)
  · simp only [cf31A5AllAerialUnqualifiedRetainedCoordinates31,dif_neg hS]
    exact (cf31A5AllAerialUnqualifiedMixedShape_contDiffOn31 (k:=k) F ha hAll S i).mono
      (fun _ hz => Set.mem_iInter.mp hz.2 (⟨S,hS⟩ : CF31A5AllAerialMixedRetained31 F))

private theorem cf31A5AllAerialUnqualifiedRetained_moments31
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) (S : CF31ARRTWRetainedSubset31 b m) :
    let w := cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val
    (∑ j, (w j).1) = 0 ∧ (∑ j, (w j).2) = 0 ∧
      (∑ j, ((w j).1^2 + (w j).2^2)) = 1 := by
  dsimp only
  by_cases hS : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i
  · let T : Finset ↥S.val := Finset.univ
    let v := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z.val.1
    have hcard : 1 < T.card := by
      change 1 < (Finset.univ : Finset ↥S.val).card
      rw [Finset.card_univ,Fintype.card_coe]
      exact S.property
    have hT : T.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hcard)
    have hp : 0 < cf31ARRTWClusterRadius31 T v :=
      cf31A5AllAerialUnqualifiedInnerRadius_pos31 F ha hAll S hS z.val.1 z.property.1.1
    simp only [cf31A5AllAerialUnqualifiedRetainedCoordinates31,dif_pos hS]
    exact cf31ARRTWClusterShape_moments31 T hT v hp
  · let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val
    let w := cf31ARRTWClusterShape31 S.val v
    have hB : S.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
    have hmpos : 0 < cf31ARRTWClusterMoment31 S.val v :=
      Set.mem_iInter.mp z.property.2 (⟨S,hS⟩ : CF31A5AllAerialMixedRetained31 F)
    have hr : 0 < cf31ARRTWClusterRadius31 S.val v := Real.sqrt_pos.mpr hmpos
    have hm := cf31ARRTWClusterShape_moments31 S.val hB v hr
    simp only [cf31A5AllAerialUnqualifiedRetainedCoordinates31,dif_neg hS]
    constructor
    · change (∑ j ∈ S.val.attach, (w j.val).1) = 0
      exact (Finset.sum_attach S.val (fun j => (w j).1)).trans hm.1
    · constructor
      · change (∑ j ∈ S.val.attach, (w j.val).2) = 0
        exact (Finset.sum_attach S.val (fun j => (w j).2)).trans hm.2.1
      · change (∑ j ∈ S.val.attach, ((w j.val).1^2+(w j.val).2^2)) = 1
        exact (Finset.sum_attach S.val (fun j => (w j).1^2+(w j).2^2)).trans hm.2.2

def cf31A5AllAerialUnqualifiedEllipsoidProduct31
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :
    CF31ARRTWEllipsoidProduct31 b m :=
  fun S => ⟨cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val,
    cf31A5AllAerialUnqualifiedRetained_moments31 F ha hAll z S⟩

theorem cf31A5AllAerialUnqualifiedEllipsoidProduct_at31
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll)
    (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    (cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll z S).val j =
      cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val j := rfl


theorem cf31A5AllAerialUnqualifiedEllipsoidProduct_inward31
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) (hr : 0 < z.val.2) :
    cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll z =
      cf31ARRTWOpenEllipsoid31
        (cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll ⟨z.val,z.property.1⟩ hr) := by
  let U := cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll ⟨z.val,z.property.1⟩ hr
  have hv : cf31DoubleOpenPoint U = cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val :=
    (cf31A5OriginalUnqualifiedRawDoubled_inwardRead31 F ha hAll ⟨z.val,z.property.1⟩ hr).symm
  funext S
  apply Subtype.ext
  funext i
  change cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val i =
    (cf31ARRTWOpenEllipsoid31 U S).val i
  rw [cf31ARRTWOpenEllipsoid_rawRead31,hv]
  by_cases hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j
  · simp only [cf31A5AllAerialUnqualifiedRetainedCoordinates31,dif_pos hS]
    exact (cf31A5AllAerialUnqualifiedInnerShape_ofPositiveRaw31 F ha hAll S hS z.val hr i).symm
  · exact dif_neg hS

#print axioms cf31A5AllAerialUnqualifiedRetainedCoordinates_contDiffOn31
#print axioms cf31A5AllAerialUnqualifiedEllipsoidProduct31
#print axioms cf31A5AllAerialUnqualifiedEllipsoidProduct_inward31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
