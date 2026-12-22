import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInwardRawAffine31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInwardInnerOpenRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullOpenNormalReads31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointEllipsoidProduct31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Inward inverse law for the same original joint S₂ ellipsoid
product. On an original open tuple the two inverse coordinates
recover the restricted original inner chart and its positive normal
scale. The actual reconstructed raw collar is positively affinely
equivalent to the given configuration, so no retained factor
changes. This proof does not use continuity or claim image openness. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

/-- The reading formulas restricted to an arbitrary original inward
configuration. These are the same two marked factor evaluations,
without reference to their ambient continuity. -/
abbrev cf31A5AllAerialInwardOpenRead31 (U : CFConfPlus31 ℝ b m)
    (j : {j : Fin m // j ∉ F.grounds}) : CF31A5PositiveAmbient31 F :=
  let B := cf31A5AllAerialInnerBlock31 F
  let S := cf31A5AllAerialFullRetained31 b m
  let w := cf31ARRTWOpenEllipsoid31 U
  let p := (w S).val (cf31A5AllAerialFullFirst31 b m)
  let q := (w S).val (cf31A5AllAerialFullOutside31 (b:=b) j.val)
  (cf31A5AllAerialInnerBlockRead31 F ha (w B).val,(-1:ℝ)^F.before*(p.2/(q.1-p.1)))

include hAll in
theorem cf31A5AllAerialInwardOpenRead_actual31 (U : CFConfPlus31 ℝ b m)
    (j : {j : Fin m // j ∉ F.grounds}) (hg : cf31A5AllAerialInwardSignedGap31 U j.val ≠ 0) :
    cf31A5AllAerialInwardOpenRead31 F ha U j = cf31A5AllAerialInwardCoordinates31 F ha U j := by
  let S := cf31A5AllAerialFullRetained31 b m
  let w := (cf31ARRTWOpenEllipsoid31 U S).val
  let p := w (cf31A5AllAerialFullFirst31 b m)
  let q := w (cf31A5AllAerialFullOutside31 (b:=b) j.val)
  let R := cf31ARRTWClusterRadius31 S.val (cf31DoubleOpenPoint U)
  obtain ⟨hR,hp,hq⟩ := cf31A5AllAerialFullOpen_normalReads31 U j.val
  change 0 < R at hR
  change p.2 = (U.air 0).2/R at hp
  change q.1-p.1 = cf31A5AllAerialInwardSignedGap31 U j.val/R at hq
  apply Prod.ext
  · exact (cf31A5AllAerialInwardInnerBlock_openRead31 F ha hAll U).2
  · change (-1:ℝ)^F.before * (p.2/(q.1-p.1)) =
      ((-1:ℝ)^F.before / cf31A5AllAerialInwardSignedGap31 U j.val)*(U.air 0).2
    rw [hp,hq]
    field_simp [hR.ne',hg] <;> ring

include hAll in
theorem cf31A5AllAerialOriginalInwardInverse31
    (U : CFConfPlus31 ℝ b m) (j : {j : Fin m // j ∉ F.grounds})
    (hsign : 0 < (-1:ℝ)^F.before *
      (((cf31ARRTWOpenEllipsoid31 U (cf31A5AllAerialFullRetained31 b m)).val
          (cf31A5AllAerialFullOutside31 (b:=b) j.val)).1 -
        ((cf31ARRTWOpenEllipsoid31 U (cf31A5AllAerialFullRetained31 b m)).val
          (cf31A5AllAerialFullFirst31 b m)).1))
    (hm : cf31A5AllAerialInwardOpenRead31 F ha U j ∈ cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    ∃ z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll,
      z.val = cf31A5AllAerialInwardOpenRead31 F ha U j ∧ 0 < z.val.2 ∧
        cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z = cf31ARRTWOpenEllipsoid31 U := by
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
      field_simp [hG] <;> ring
    rw [e]
    exact div_pos hpg (sq_pos_of_ne_zero hG)
  let u := cf31A5AllAerialInwardCoordinates31 F ha U j
  have hu : cf31A5AllAerialInwardOpenRead31 F ha U j = u :=
    cf31A5AllAerialInwardOpenRead_actual31 F ha hAll U j hG
  have hmU : u ∈ cf31A5AllAerialMixedCommonOpen31 F h ha y hAll := by
    rw [← hu]
    exact hm
  let z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll := ⟨u,hmU⟩
  have hz : 0 < z.val.2 := mul_pos hl (U.positive 0)
  refine ⟨z,hu.symm,hz,?_⟩
  obtain ⟨hp,hq⟩ := cf31A5AllAerialMixedCommonOpen_inwardRead31 F h ha y hAll z.val z.property hz
  let x : OpenChart ℝ (F.aerials.card-1) F.grounds.card :=
    ⟨z.val.1,cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property⟩
  let X := cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x
  have gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      X y (cfRealExactGroundMark31 F) z.val.2 := hq
  let V := cfRealActualNearConfig31 F h X y z.val.2 hz gaps
  let a : ℝ × ℝ := (cfRealNearCenter31 F h y-L*(U.air 0).1,0)
  have haff : cf31DoubleOpenPoint V = fun i => a+L • cf31DoubleOpenPoint U i := by
    calc
      _ = cf31A5AllAerialRawDoubledCollar31 F h X y z.val.2 :=
        (cf31A5AllAerialRawDoubledCollar_positive31 F h X y z.val.2 hz gaps).symm
      _ = cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val := by
        funext i
        have e := cf31A5AllAerialAmbientRawDoubled_actual31 F h ha y hAll x z.val.2 i
        have ez : (x.val,z.val.2) = z.val := Prod.ext rfl rfl
        rw [ez] at e
        exact e.symm
      _ = _ := cf31A5AllAerialInwardRawDoubled_affine31 F h ha y hAll U j hG
  funext T
  apply Subtype.ext
  funext i
  calc
    _ = (cf31ARRTWOpenEllipsoid31 V T).val i :=
      (cf31A5AllAerialJointEllipsoidProduct_at31 F h ha y hAll z T i).trans
        (cf31A5AllAerialJointRetainedCoordinates_positiveRead31 F h ha y hAll z hz gaps T i)
    _ = cf31ARRTWClusterShape31 T.val (cf31DoubleOpenPoint V) i.val :=
      cf31ARRTWOpenEllipsoid_rawRead31 V T i
    _ = cf31ARRTWClusterShape31 T.val (cf31DoubleOpenPoint U) i.val := by
      rw [haff]
      exact cf31ARRTWClusterShape_affine31 T.val (cf31DoubleOpenPoint U) a L
        ⟨i.val,i.property⟩ hl i.val
    _ = (cf31ARRTWOpenEllipsoid31 U T).val i := (cf31ARRTWOpenEllipsoid_rawRead31 U T i).symm

#print axioms cf31A5AllAerialInwardOpenRead_actual31
#print axioms cf31A5AllAerialOriginalInwardInverse31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
