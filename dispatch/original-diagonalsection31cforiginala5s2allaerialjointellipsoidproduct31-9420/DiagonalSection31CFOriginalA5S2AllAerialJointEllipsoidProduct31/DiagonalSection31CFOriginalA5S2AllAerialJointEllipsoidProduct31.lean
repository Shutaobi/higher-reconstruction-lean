import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointRetainedCoordinates31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31

/-! Centered moment-one packaging of every original retained factor on
the native joint common open, with literal readback to the original
ordered doubled-open ellipsoid on the inward part. This introduces no
renormalization and does not assert closure membership yet. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped BigOperators Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

private theorem cf31A5AllAerialJointRetained_moments31
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) (S : CF31ARRTWRetainedSubset31 b m) :
    let w := cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val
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
      (cf31A5AllAerialAmbientInnerEllipsoid_contDiffOn31 (k:=1) F h ha hAll S hS).1
        z.val.1 (cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property)
    simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_pos hS]
    exact cf31ARRTWClusterShape_moments31 T hT v hp
  · let v := cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val
    let w := cf31ARRTWClusterShape31 S.val v
    have hB : S.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
    have hr : 0 < cf31ARRTWClusterRadius31 S.val v :=
      (cf31A5AllAerialMixedCommonOpen_radius31 (k:=1) F h ha y hAll
        (⟨S,hS⟩ : CF31A5AllAerialMixedRetained31 F)).1 z.val z.property
    have hm := cf31ARRTWClusterShape_moments31 S.val hB v hr
    simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_neg hS]
    constructor
    · change (∑ j ∈ S.val.attach, (w j.val).1) = 0
      exact (Finset.sum_attach S.val (fun j => (w j).1)).trans hm.1
    · constructor
      · change (∑ j ∈ S.val.attach, (w j.val).2) = 0
        exact (Finset.sum_attach S.val (fun j => (w j).2)).trans hm.2.1
      · change (∑ j ∈ S.val.attach, ((w j.val).1^2+(w j.val).2^2)) = 1
        exact (Finset.sum_attach S.val (fun j => (w j).1^2+(w j).2^2)).trans hm.2.2

def cf31A5AllAerialJointEllipsoidProduct31
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    CF31ARRTWEllipsoidProduct31 b m :=
  fun S => ⟨cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val,
    cf31A5AllAerialJointRetained_moments31 F h ha y hAll z S⟩

theorem cf31A5AllAerialJointEllipsoidProduct_at31
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll)
    (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z S).val j =
      cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val j := rfl

theorem cf31A5AllAerialJointRetainedCoordinates_positiveRead31
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll)
    (hr : 0 < z.val.2)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha
        ⟨z.val.1,cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property⟩)
      y (cfRealExactGroundMark31 F) z.val.2)
    (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    let X := cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha
      ⟨z.val.1,cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property⟩
    cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val j =
      (cf31ARRTWOpenEllipsoid31 (cfRealActualNearConfig31 F h X y z.val.2 hr gaps) S).val j := by
  let x : OpenChart ℝ (F.aerials.card-1) F.grounds.card :=
    ⟨z.val.1,cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property⟩
  let X := cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x
  let U := cfRealActualNearConfig31 F h X y z.val.2 hr gaps
  change cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val j =
    (cf31ARRTWOpenEllipsoid31 U S).val j
  by_cases hS : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i
  · have hv : cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z.val.1 =
        cf31A5AllAerialInternalDoublePoint31 F h X hAll S hS :=
      funext (cf31A5AllAerialAmbientInnerDoubled_actual31 F h ha hAll S hS x)
    simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_pos hS,hv]
    exact (cf31A5AllAerialInternalEllipsoid_openRead31 F h X y hAll S hS j z.val.2 hr gaps).symm
  · have hv : cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val =
        cf31A5AllAerialRawDoubledCollar31 F h X y z.val.2 := by
      funext i
      have e := cf31A5AllAerialAmbientRawDoubled_actual31 F h ha y hAll x z.val.2 i
      have hz : (x.val,z.val.2) = z.val := Prod.ext rfl rfl
      rw [hz] at e
      exact e
    simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_neg hS,hv]
    rw [cf31A5AllAerialRawDoubledCollar_positive31 F h X y z.val.2 hr gaps]
    exact (cf31ARRTWOpenEllipsoid_rawRead31 U S j).symm

theorem cf31A5AllAerialJointEllipsoidProduct_inward31
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) (hr : 0 < z.val.2) :
    ∃ U : CFConfPlus31 ℝ b m,
      cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z = cf31ARRTWOpenEllipsoid31 U := by
  obtain ⟨hp,hz⟩ := cf31A5AllAerialMixedCommonOpen_inwardRead31 F h ha y hAll
    z.val z.property hr
  let x : OpenChart ℝ (F.aerials.card-1) F.grounds.card :=
    ⟨z.val.1,cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property⟩
  let X := cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x
  have gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      X y (cfRealExactGroundMark31 F) z.val.2 := hz
  let U := cfRealActualNearConfig31 F h X y z.val.2 hr gaps
  refine ⟨U,?_⟩
  funext S
  apply Subtype.ext
  funext j
  exact (cf31A5AllAerialJointEllipsoidProduct_at31 F h ha y hAll z S j).trans
    (cf31A5AllAerialJointRetainedCoordinates_positiveRead31 F h ha y hAll z hr gaps S j)

#print axioms cf31A5AllAerialJointEllipsoidProduct31
#print axioms cf31A5AllAerialJointEllipsoidProduct_at31
#print axioms cf31A5AllAerialJointRetainedCoordinates_positiveRead31
#print axioms cf31A5AllAerialJointEllipsoidProduct_inward31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
