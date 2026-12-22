import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInwardAffine31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseOpen31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialOriginalInwardInverse31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp

/-! Relatively-open target for the literal no-Clean original S₂
collar and the exact inward right inverse. The sign and the two
readings are those of the already-fixed native retained factors.
No atlas for other trees, boundary-partition theorem or Stokes
law follows from this open-configuration calculation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialUnqualifiedInverseOpen31 (j : {j : Fin m // j ∉ F.grounds}) :
    Set (CF31ARRTWEllipsoidProduct31 b m) :=
  cf31A5AllAerialInverseSignRegion31 F ha j ∩
    (cf31A5AllAerialJointInverseCoordinates31 F ha j) ⁻¹'
      (cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll)

theorem cf31A5AllAerialUnqualifiedInverseOpen_isOpen31 (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (cf31A5AllAerialUnqualifiedInverseOpen31 F ha hAll j) := by
  let P := CF31ARRTWEllipsoidProduct31 b m
  let S := cf31A5AllAerialInverseSignRegion31 F ha j
  let O := cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll
  let f := cf31A5AllAerialJointInverseCoordinates31 F ha j
  let g (w : S) := f w.val
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp
    ((cf31A5AllAerialJointInverseCoordinates_continuousOn31 F ha j).mono
      (cf31A5AllAerialInverseSignRegion_subsetDenominators31 F ha j))
  have hV : IsOpen (g ⁻¹' O) :=
    (cf31A5AllAerialUnqualifiedCommonOpen_isOpen31 F ha hAll).preimage hg
  obtain ⟨V,hvo,he⟩ := isOpen_induced_iff.mp hV
  have hT : cf31A5AllAerialUnqualifiedInverseOpen31 F ha hAll j = S ∩ V := by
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

theorem cf31A5AllAerialUnqualifiedInwardInverse31
    (hTwo : m-F.grounds.card+1 = 2) (U : CFConfPlus31 ℝ b m) (j : {j : Fin m // j ∉ F.grounds})
    (hsign : 0 < (-1:ℝ)^F.before *
      (((cf31ARRTWOpenEllipsoid31 U (cf31A5AllAerialFullRetained31 b m)).val
          (cf31A5AllAerialFullOutside31 (b:=b) j.val)).1 -
        ((cf31ARRTWOpenEllipsoid31 U (cf31A5AllAerialFullRetained31 b m)).val
          (cf31A5AllAerialFullFirst31 b m)).1))
    (hm : cf31A5AllAerialInwardOpenRead31 F ha U j ∈ cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :
    ∃ z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll,
      z.val = cf31A5AllAerialInwardOpenRead31 F ha U j ∧ 0 < z.val.2 ∧
        cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll z = cf31ARRTWOpenEllipsoid31 U := by
  let S := cf31A5AllAerialFullRetained31 b m
  let w := (cf31ARRTWOpenEllipsoid31 U S).val
  let R := cf31ARRTWClusterRadius31 S.val (cf31DoubleOpenPoint U)
  let ε : ℝ := (-1:ℝ)^F.before
  let g := cf31A5AllAerialInwardSignedGap31 U j.val
  let D₀ := (w (cf31A5AllAerialFullOutside31 (b:=b) j.val)).1 -
    (w (cf31A5AllAerialFullFirst31 b m)).1
  obtain ⟨hR,_hp,hD⟩ := cf31A5AllAerialFullOpen_normalReads31 U j.val
  change 0 < R at hR
  change D₀ = g/R at hD
  change 0 < ε*D₀ at hsign
  have hmul : (ε*D₀)*R = ε*g := by rw [hD,mul_assoc,div_mul_cancel₀ _ hR.ne']
  have hpg : 0 < ε*g := by
    rw [← hmul]
    exact mul_pos hsign hR
  have hG : g ≠ 0 := fun e => by rw [e,mul_zero] at hpg; exact lt_irrefl 0 hpg
  let L := cf31A5AllAerialInwardAffineScale31 F U j.val
  have hl : 0 < L := by
    change 0 < ε/g
    have e : ε/g = (ε*g)/g^2 := by
      field_simp [hG]
    rw [e]
    exact div_pos hpg (sq_pos_of_ne_zero hG)
  let u := cf31A5AllAerialInwardCoordinates31 F ha U j
  have hu : cf31A5AllAerialInwardOpenRead31 F ha U j = u :=
    cf31A5AllAerialInwardOpenRead_actual31 F ha hAll U j hG
  have hmU : u ∈ cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll := by
    rw [← hu]
    exact hm
  let z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll := ⟨u,hmU⟩
  have hz : 0 < z.val.2 := mul_pos hl (U.positive 0)
  refine ⟨z,hu.symm,hz,?_⟩
  let V := cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll ⟨z.val,z.property.1⟩ hz
  let a : ℝ × ℝ := ((((cfRealExactGroundMark31 F).val : ℝ)-L*(U.air 0).1),(0:ℝ))
  have haff : cf31DoubleOpenPoint V = fun i => a+L • cf31DoubleOpenPoint U i := by
    calc
      _ = cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val :=
        (cf31A5OriginalUnqualifiedRawDoubled_inwardRead31 F ha hAll ⟨z.val,z.property.1⟩ hz).symm
      _ = _ := cf31A5AllAerialUnqualifiedInwardRawDoubled_affine31 F ha hAll hTwo U j hG
  funext T
  apply Subtype.ext
  funext i
  calc
    _ = (cf31ARRTWOpenEllipsoid31 V T).val i :=
      congrArg (fun W : CF31ARRTWEllipsoidProduct31 b m => (W T).val i)
        (cf31A5AllAerialUnqualifiedEllipsoidProduct_inward31 F ha hAll z hz)
    _ = cf31ARRTWClusterShape31 T.val (cf31DoubleOpenPoint V) i.val :=
      cf31ARRTWOpenEllipsoid_rawRead31 V T i
    _ = cf31ARRTWClusterShape31 T.val (cf31DoubleOpenPoint U) i.val := by
      rw [haff]
      exact cf31ARRTWClusterShape_affine31 T.val (cf31DoubleOpenPoint U) a L
        ⟨i.val,i.property⟩ hl i.val
    _ = (cf31ARRTWOpenEllipsoid31 U T).val i := (cf31ARRTWOpenEllipsoid_rawRead31 U T i).symm

#print axioms cf31A5AllAerialUnqualifiedInverseOpen_isOpen31
#print axioms cf31A5AllAerialUnqualifiedInwardInverse31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
