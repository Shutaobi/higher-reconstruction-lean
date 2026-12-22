import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseContinuous31
import Batteries.Tactic.OpenPrivate

/-! The ambient sign domain of the actual all-aerial S₂ collar
inverse and its restriction to the already-verified joint common
open set. Both inequalities refer to the original two retained
factors. In particular the full ground gap need not itself be
positive: its sign is the original exterior-ground position.
No inward surjectivity or chart installation is used here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

open private cf31A5AllAerialInverseInnerHeight_continuous31
  cf31A5AllAerialInverseFullGap_continuous31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseContinuous31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialInverseSignRegion31 (j : {j : Fin m // j ∉ F.grounds}) :
    Set (CF31ARRTWEllipsoidProduct31 b m) :=
  {w | 0 < cf31A5AllAerialInverseInnerHeight31 F ha w ∧
    0 < (-1:ℝ)^F.before * cf31A5AllAerialInverseFullGap31 (b:=b) j.val w}

theorem cf31A5AllAerialInverseSignRegion_isOpen31 (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (cf31A5AllAerialInverseSignRegion31 F ha j) := by
  have hgap : Continuous (fun w : CF31ARRTWEllipsoidProduct31 b m =>
      (-1:ℝ)^F.before * cf31A5AllAerialInverseFullGap31 (b:=b) j.val w) :=
    continuous_const.mul (cf31A5AllAerialInverseFullGap_continuous31 (b:=b) j.val)
  exact (isOpen_Ioi.preimage (cf31A5AllAerialInverseInnerHeight_continuous31 F ha)).inter
    (isOpen_Ioi.preimage hgap)

theorem cf31A5AllAerialInverseSignRegion_subsetDenominators31 (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5AllAerialInverseSignRegion31 F ha j ⊆ cf31A5AllAerialInverseDenominators31 F ha j := by
  intro w hw
  have hn : cf31A5AllAerialInverseInnerHeight31 F ha w ≠ 0 := hw.1.ne'
  have hd : cf31A5AllAerialInverseFullGap31 (b:=b) j.val w ≠ 0 := by
    intro hz
    have hp : 0 < (-1:ℝ)^F.before * cf31A5AllAerialInverseFullGap31 (b:=b) j.val w := hw.2
    rw [hz,mul_zero] at hp
    exact (lt_irrefl (0:ℝ)) hp
  exact ⟨hn,hd⟩

def cf31A5AllAerialJointInverseOpen31 (j : {j : Fin m // j ∉ F.grounds}) :
    Set (CF31ARRTWEllipsoidProduct31 b m) :=
  cf31A5AllAerialInverseSignRegion31 F ha j ∩
    (cf31A5AllAerialJointInverseCoordinates31 F ha j) ⁻¹'
      (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll)

theorem cf31A5AllAerialJointInverseOpen_isOpen31 (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (cf31A5AllAerialJointInverseOpen31 F h ha y hAll j) := by
  let P := CF31ARRTWEllipsoidProduct31 b m
  let S := cf31A5AllAerialInverseSignRegion31 F ha j
  let O := cf31A5AllAerialMixedCommonOpen31 F h ha y hAll
  let f := cf31A5AllAerialJointInverseCoordinates31 F ha j
  let g (w : S) := f w.val
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp
    ((cf31A5AllAerialJointInverseCoordinates_continuousOn31 F ha j).mono
      (cf31A5AllAerialInverseSignRegion_subsetDenominators31 F ha j))
  have hV : IsOpen (g ⁻¹' O) :=
    (cf31A5AllAerialMixedCommonOpen_isOpen31 F h ha y hAll).preimage hg
  obtain ⟨V,hvo,he⟩ := isOpen_induced_iff.mp hV
  have hT : cf31A5AllAerialJointInverseOpen31 F h ha y hAll j = S ∩ V := by
    ext w
    constructor
    · rintro ⟨hs,hw⟩
      have hmem : (⟨w,hs⟩ : S) ∈ g ⁻¹' O := hw
      have hv : (⟨w,hs⟩ : S) ∈ (Subtype.val : S → P) ⁻¹' V := by
        rw [he]
        exact hmem
      exact ⟨hs,hv⟩
    · rintro ⟨hs,hw⟩
      have hv : (⟨w,hs⟩ : S) ∈ (Subtype.val : S → P) ⁻¹' V := hw
      have hmem : (⟨w,hs⟩ : S) ∈ g ⁻¹' O := by
        rw [← he]
        exact hv
      exact ⟨hs,hmem⟩
  rw [hT]
  exact (cf31A5AllAerialInverseSignRegion_isOpen31 F ha j).inter hvo

#print axioms cf31A5AllAerialInverseSignRegion_isOpen31
#print axioms cf31A5AllAerialInverseSignRegion_subsetDenominators31
#print axioms cf31A5AllAerialJointInverseOpen_isOpen31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
