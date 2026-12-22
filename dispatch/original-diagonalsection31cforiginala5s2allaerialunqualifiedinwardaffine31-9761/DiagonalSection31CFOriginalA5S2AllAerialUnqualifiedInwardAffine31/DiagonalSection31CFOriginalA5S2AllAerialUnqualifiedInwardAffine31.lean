import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedCommonOpen31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInwardRawAffine31
import HigherReconstruction.DiagonalSection31CFOriginalA5RealTwoGroundWithoutClean31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual 3051 collar, without graph Clean, reconstructs the
original open doubled configuration after the literal two marked
factor readings. The affine rescaling is by the signed discrepancy
of the same first aerial and exterior real point. Its positivity
is a subsequent consequence of the native target sign-open. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5JointAirIndex31 cf31A5JointGroundIndex31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialUnqualifiedInwardRawDoubled_affine31
    (hTwo : m-F.grounds.card+1 = 2) (U : CFConfPlus31 ℝ b m)
    (j : {j : Fin m // j ∉ F.grounds})
    (hG : cf31A5AllAerialInwardSignedGap31 U j.val ≠ 0) :
    let Ls := cf31A5AllAerialInwardAffineScale31 F U j.val
    let q : ℝ := (cfRealExactGroundMark31 F).val
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (cf31A5AllAerialInwardCoordinates31 F ha U j) =
      fun i => (q-Ls*(U.air 0).1,0) + Ls • cf31DoubleOpenPoint U i := by
  intro Ls q
  let r := cf31A5AllAerialInwardNormal31 F U j.val
  let X := (cf31A5AllAerialInwardInnerChart31 F ha U).val
  have hs : r = Ls * (U.air 0).2 := rfl
  have hp : (U.air 0).2 ≠ 0 := (U.positive 0).ne'
  have haff : Ls * (U.real j.val-(U.air 0).1) = (-1:ℝ)^F.before :=
    div_mul_cancel₀ _ hG
  have air (i : Fin (b+1)) :
      cf31A5OriginalUnqualifiedParentPoint31 F ha hAll X r (.inl i) =
        (q-Ls*(U.air 0).1,0) + Ls • U.air i := by
    rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll X r i]
    have e : aerial X (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i) =
        cfAffinePointNormalize31 (U.air 0).1 (U.air 0).2 (U.air i) :=
      cf31A5AllAerialInwardInnerChart_aerial31 F ha hAll U i
    rw [e,hs]
    apply Prod.ext
    · change q+(Ls*(U.air 0).2)*(((U.air i).1-(U.air 0).1)/(U.air 0).2) =
        q-Ls*(U.air 0).1+Ls*(U.air i).1
      field_simp [hp]
      ring
    · change (Ls*(U.air 0).2)*((U.air i).2/(U.air 0).2) = 0+Ls*(U.air i).2
      field_simp [hp]
      ring
  funext i
  rcases i with i | (i | i)
  · exact air i
  · change bar (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll X r (.inl i)) =
      (q-Ls*(U.air 0).1,0) + Ls • bar (U.air i)
    rw [air]
    apply Prod.ext
    · rfl
    · change -(0+Ls*(U.air i).2) = 0+Ls*(-(U.air i).2)
      rw [zero_add,zero_add,mul_neg]
  · change ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll X r (.inr i)).1,0) =
      (q-Ls*(U.air 0).1,0) + Ls • (U.real i,0)
    by_cases hi : i ∈ F.grounds
    · rw [cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll X r i hi]
      have e : X (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩)) =
          (U.real i-(U.air 0).1)/(U.air 0).2 :=
        cf31A5AllAerialInwardInnerChart_ground31 F ha hAll U i hi
      apply Prod.ext
      · change q+r*X (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩)) =
          q-Ls*(U.air 0).1+Ls*U.real i
        rw [hs,e]
        field_simp [hp]
        ring
      · change 0 = (0:ℝ)+Ls*0
        rw [mul_zero,zero_add]
    · have he : (⟨i,hi⟩ : {j : Fin m // j ∉ F.grounds}) = j :=
        cf31A5AllAerialUnqualifiedOutsideGround_unique31 F hTwo ⟨i,hi⟩ j
      have hj : i = j.val := congrArg Subtype.val he
      subst i
      rw [cf31A5OriginalUnqualifiedOutsideGround31 F ha hAll X r j]
      apply Prod.ext
      · change ((cfRealExactGroundOutside31 F j).val : ℝ) = q-Ls*(U.air 0).1+Ls*U.real j.val
        have hg : ((cfRealExactGroundOutside31 F j).val : ℝ)-q = (-1:ℝ)^F.before :=
          cf31A5OriginalTwoGround_signedGap31 F hTwo j
        calc
          _ = (-1:ℝ)^F.before+q := sub_eq_iff_eq_add.mp hg
          _ = q-Ls*(U.air 0).1+Ls*U.real j.val := by rw [← haff]; ring
      · change 0 = (0:ℝ)+Ls*0
        rw [mul_zero,zero_add]

#print axioms cf31A5AllAerialUnqualifiedInwardRawDoubled_affine31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
