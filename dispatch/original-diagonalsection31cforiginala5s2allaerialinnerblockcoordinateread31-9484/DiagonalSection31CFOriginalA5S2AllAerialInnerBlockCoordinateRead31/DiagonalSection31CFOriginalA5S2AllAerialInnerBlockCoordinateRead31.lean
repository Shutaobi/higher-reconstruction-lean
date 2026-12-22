import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInnerBlockLabels31
import Mathlib.Tactic.Ring

/-! The internal retained factor B consists of exactly the original
doubled aerial labels and the true consecutive inner ground labels.
Its positive first-upper height gives the original first-aerial
coordinate read, including at zero parent scale. No normalization of
the collapsed raw restriction of the full factor is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (h : F.Clean) (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

abbrev cf31A5AllAerialInnerBlockFirst31 : ↥(cf31A5AllAerialInnerBlock31 F).val :=
  cf31A5AllAerialInnerBlockFromLabel31 F ha (.inl 0)

/-- Read an inner slot directly in the B ellipsoid using the same
normalization as the original first-aerial chart. The common height
is the true first-upper height, not an absolute parent gap. -/
def cf31A5AllAerialInnerBlockRead31
    (w : ↥(cf31A5AllAerialInnerBlock31 F).val → ℝ × ℝ) : CF31A5InnerAmbient31 F
  | .inl (i,false) =>
      ((w (cf31A5AllAerialInnerBlockFromLabel31 F ha (.inl i.succ))).1 -
        (w (cf31A5AllAerialInnerBlockFirst31 F ha)).1) /
        (w (cf31A5AllAerialInnerBlockFirst31 F ha)).2
  | .inl (i,true) =>
      (w (cf31A5AllAerialInnerBlockFromLabel31 F ha (.inl i.succ))).2 /
        (w (cf31A5AllAerialInnerBlockFirst31 F ha)).2
  | .inr i =>
      ((w (cf31A5AllAerialInnerBlockFromLabel31 F ha (.inr (.inr i)))).1 -
        (w (cf31A5AllAerialInnerBlockFirst31 F ha)).1) /
        (w (cf31A5AllAerialInnerBlockFirst31 F ha)).2

private theorem cf31A5AllAerialInnerBlock_meanIm_zero31 (X : CF31A5InnerAmbient31 F) :
    (cf31ARRTWClusterCenter31 (Finset.univ : Finset ↥(cf31A5AllAerialInnerBlock31 F).val)
      (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll (cf31A5AllAerialInnerBlock31 F)
        (cf31A5AllAerialInnerBlock_inside31 F) X)).2 = 0 := by
  let B := cf31A5AllAerialInnerBlock31 F
  let J := CFDoubleLabels31 (F.aerials.card-1) F.grounds.card
  let E := cf31A5AllAerialInnerBlockLabelEquiv31 F ha hAll
  let v := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll B (cf31A5AllAerialInnerBlock_inside31 F) X
  let p : J → ℝ × ℝ
    | .inl i => aerial X i
    | .inr (.inl i) => bar (aerial X i)
    | .inr (.inr i) => (X (.inr i),0)
  have he : (∑ i : ↥B.val, (v i).2) = ∑ i : J, (p i).2 :=
    Equiv.sum_comp E (fun i => (p i).2)
  change (∑ i : ↥B.val, (v i).2) / ((Finset.univ : Finset ↥B.val).card : ℝ) = 0
  rw [he]
  have ep : (∑ i : J, (p i).2) = 0 := by
    simp only [J,Fintype.sum_sum_type]
    change (∑ i : Fin (F.aerials.card-1+1), (aerial X i).2) +
      ((∑ i : Fin (F.aerials.card-1+1), -(aerial X i).2) +
        (∑ _ : Fin F.grounds.card, (0:ℝ))) = 0
    rw [Finset.sum_const_zero,add_zero,Finset.sum_neg_distrib,add_neg_cancel]
  rw [ep,zero_div]

theorem cf31A5AllAerialInnerBlock_jointRead31
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    let B := cf31A5AllAerialInnerBlock31 F
    let w := cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll B z.val
    0 < (w (cf31A5AllAerialInnerBlockFirst31 F ha)).2 ∧
      cf31A5AllAerialInnerBlockRead31 F ha w = z.val.1 := by
  intro B w
  let X := z.val.1
  let hB := cf31A5AllAerialInnerBlock_inside31 F
  let v := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll B hB X
  let T : Finset ↥B.val := Finset.univ
  let a := cf31ARRTWClusterCenter31 T v
  let R := cf31ARRTWClusterRadius31 T v
  let f := cf31A5AllAerialInnerBlockFromLabel31 F ha
  have hp : 0 < R :=
    (cf31A5AllAerialAmbientInnerEllipsoid_contDiffOn31 (k:=1) F h ha hAll B hB).1
      X (cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property)
  have ha₂ : a.2 = 0 := cf31A5AllAerialInnerBlock_meanIm_zero31 F ha hAll X
  have hv (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
      v (f q) = match q with
        | .inl i => aerial X i
        | .inr (.inl i) => bar (aerial X i)
        | .inr (.inr i) => (X (.inr i),0) := by
    change (match cf31A5AllAerialInternalLabel31 F ha hAll B hB (f q) with
      | .inl i => aerial X i
      | .inr (.inl i) => bar (aerial X i)
      | .inr (.inr i) => (X (.inr i),0)) = _
    rw [cf31A5AllAerialInnerBlock_labelRoundtrip31 F ha hAll q]
  have hv₀ : v (f (.inl 0)) = (0,1) := hv (.inl 0)
  have hw (j : ↥B.val) : w j = cf31ARRTWClusterShape31 T v j := by
    have hS : ∀ i ∈ B.val, cf31A5AllAerialCollarClusterLabel31 F i := hB
    change (if p : ∀ i ∈ B.val, cf31A5AllAerialCollarClusterLabel31 F i then
        cf31ARRTWClusterShape31 T (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll B p X) j
      else cf31ARRTWClusterShape31 B.val (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val) j.val) =
        cf31ARRTWClusterShape31 T v j
    exact dif_pos hS
  have hh : (w (f (.inl 0))).2 = R⁻¹ := by
    rw [hw]
    change R⁻¹*((v (f (.inl 0))).2-a.2) = R⁻¹
    rw [hv₀,ha₂]
    change R⁻¹*(1-0) = R⁻¹
    rw [sub_zero,mul_one]
  have hri : 0 < R⁻¹ := inv_pos.mpr hp
  refine ⟨?_,?_⟩
  · change 0 < (w (f (.inl 0))).2
    rw [hh]
    exact hri
  have hreal (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
      ((w (f q)).1-(w (f (.inl 0))).1) / (w (f (.inl 0))).2 = (v (f q)).1 := by
    rw [hh,hw,hw]
    change (R⁻¹*((v (f q)).1-a.1)-R⁻¹*((v (f (.inl 0))).1-a.1))/R⁻¹ = (v (f q)).1
    rw [hv₀]
    have e : R⁻¹*((v (f q)).1-a.1)-R⁻¹*((0:ℝ)-a.1) = R⁻¹*(v (f q)).1 := by ring
    rw [e,mul_comm (R⁻¹),mul_div_cancel_right₀ _ hri.ne']
  have him (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
      (w (f q)).2 / (w (f (.inl 0))).2 = (v (f q)).2 := by
    rw [hh,hw]
    change (R⁻¹*((v (f q)).2-a.2))/R⁻¹ = (v (f q)).2
    rw [ha₂,sub_zero,mul_comm (R⁻¹),mul_div_cancel_right₀ _ hri.ne']
  funext j
  rcases j with ⟨i,c⟩ | i
  · cases c
    · exact (hreal (.inl i.succ)).trans (congrArg (fun p : ℝ × ℝ => p.1) (hv (.inl i.succ)))
    · exact (him (.inl i.succ)).trans (congrArg (fun p : ℝ × ℝ => p.2) (hv (.inl i.succ)))
  · exact (hreal (.inr (.inr i))).trans (congrArg (fun p : ℝ × ℝ => p.1) (hv (.inr (.inr i))))

#print axioms cf31A5AllAerialInnerBlock_jointRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
