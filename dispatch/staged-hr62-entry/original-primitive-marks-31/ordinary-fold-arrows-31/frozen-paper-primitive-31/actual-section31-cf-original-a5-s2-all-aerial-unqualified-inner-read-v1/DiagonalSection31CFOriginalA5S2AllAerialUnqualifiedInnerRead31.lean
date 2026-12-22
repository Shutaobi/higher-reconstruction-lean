import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInnerBlockCoordinateRead31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

/-! Read the exact normalized first-aerial frame back from its
whole B ellipsoid in the original 3051 collar, with no assumption on
the graph's edge set. The returned inner chart is unchanged even at
zero parent radius; no division by that radius occurs. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical

open private cf31A5AllAerialInnerBlock_meanIm_zero31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInnerBlockCoordinateRead31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialUnqualifiedInnerRead31
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :
    let B := cf31A5AllAerialInnerBlock31 F
    let w := cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll B z.val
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
  have hp : 0 < R := cf31A5AllAerialUnqualifiedInnerRadius_pos31 F ha hAll B hB X
    z.property.1.1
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
      else cf31ARRTWClusterShape31 B.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val) j.val) =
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

#print axioms cf31A5AllAerialUnqualifiedInnerRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
