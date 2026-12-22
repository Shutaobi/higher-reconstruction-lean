import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInwardInnerChart31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact inward affine reconstruction on the actual first-aerial
inner chart and original all-aerial S₂ collar. For an arbitrary
original ordered open configuration use its same first upper
point and unique actual outside ground. The proof does not use an
inverse-continuity lemma, a range condition, or a corner atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5JointAirIndex31 cf31A5JointGroundIndex31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

abbrev cf31A5AllAerialInwardSignedGap31 (U : CFConfPlus31 ℝ b m) (j : Fin m) : ℝ :=
  U.real j - (U.air 0).1

abbrev cf31A5AllAerialInwardAffineScale31 (U : CFConfPlus31 ℝ b m) (j : Fin m) : ℝ :=
  (-1:ℝ)^F.before / cf31A5AllAerialInwardSignedGap31 U j

abbrev cf31A5AllAerialInwardNormal31 (U : CFConfPlus31 ℝ b m) (j : Fin m) : ℝ :=
  cf31A5AllAerialInwardAffineScale31 F U j * (U.air 0).2

def cf31A5AllAerialInwardCoordinates31 (U : CFConfPlus31 ℝ b m)
    (j : {j : Fin m // j ∉ F.grounds}) : CF31A5PositiveAmbient31 F :=
  ((cf31A5AllAerialInwardInnerChart31 F ha U).val,cf31A5AllAerialInwardNormal31 F U j.val)

include h ha y hAll in
theorem cf31A5AllAerialInwardRawDoubled_affine31
    (U : CFConfPlus31 ℝ b m) (j : {j : Fin m // j ∉ F.grounds})
    (hG : cf31A5AllAerialInwardSignedGap31 U j.val ≠ 0) :
    let Ls := cf31A5AllAerialInwardAffineScale31 F U j.val
    let q := cfRealNearCenter31 F h y
    cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll (cf31A5AllAerialInwardCoordinates31 F ha U j) =
      fun i => (q-Ls*(U.air 0).1,0) + Ls • cf31DoubleOpenPoint U i := by
  intro Ls q
  let r := cf31A5AllAerialInwardNormal31 F U j.val
  let X := (cf31A5AllAerialInwardInnerChart31 F ha U).val
  have hs : r = Ls * (U.air 0).2 := rfl
  have hp : (U.air 0).2 ≠ 0 := (U.positive 0).ne'
  have haff : Ls * (U.real j.val-(U.air 0).1) = (-1:ℝ)^F.before := by
    exact div_mul_cancel₀ _ hG
  funext i
  rcases i with i | (i | i)
  · change cfAffinePoint31 q r (aerial X (cf31A5JointAirIndex31 F ha hAll i)) =
      (q-Ls*(U.air 0).1,0) + Ls • U.air i
    rw [show aerial X (cf31A5JointAirIndex31 F ha hAll i) = _ from
      cf31A5AllAerialInwardInnerChart_aerial31 F ha hAll U i,hs]
    apply Prod.ext
    · change q+(Ls*(U.air 0).2)*(((U.air i).1-(U.air 0).1)/(U.air 0).2) =
        q-Ls*(U.air 0).1+Ls*(U.air i).1
      field_simp [hp]
      <;> ring
    · change (Ls*(U.air 0).2)*((U.air i).2/(U.air 0).2) = 0+Ls*(U.air i).2
      field_simp [hp]
      <;> ring
  · change bar (cfAffinePoint31 q r (aerial X (cf31A5JointAirIndex31 F ha hAll i))) =
      (q-Ls*(U.air 0).1,0) + Ls • bar (U.air i)
    rw [show aerial X (cf31A5JointAirIndex31 F ha hAll i) = _ from
      cf31A5AllAerialInwardInnerChart_aerial31 F ha hAll U i,hs]
    apply Prod.ext
    · change q+(Ls*(U.air 0).2)*(((U.air i).1-(U.air 0).1)/(U.air 0).2) =
        q-Ls*(U.air 0).1+Ls*(U.air i).1
      field_simp [hp]
      <;> ring
    · change -((Ls*(U.air 0).2)*((U.air i).2/(U.air 0).2)) = 0+Ls*(-(U.air i).2)
      field_simp [hp]
      <;> ring
  · by_cases hi : i ∈ F.grounds
    · simp only [cf31A5AllAerialAmbientRawDoubled31,dif_pos hi]
      have e : X (.inr (cf31A5JointGroundIndex31 F i hi)) =
          (U.real i-(U.air 0).1)/(U.air 0).2 :=
        cf31A5AllAerialInwardInnerChart_ground31 F ha hAll U i hi
      apply Prod.ext
      · change q+r*X (.inr (cf31A5JointGroundIndex31 F i hi)) = q-Ls*(U.air 0).1+Ls*U.real i
        rw [hs,e]
        field_simp [hp]
        <;> ring
      · change 0 = (0:ℝ)+Ls*0
        rw [mul_zero,zero_add]
    · have hj : (⟨i,hi⟩ : {j : Fin m // j ∉ F.grounds}) = j :=
        cf31A5AllAerialOutsideGround_unique31 F h y hAll ⟨i,hi⟩ j
      have ei : i = j.val := congrArg Subtype.val hj
      subst i
      let z := cf31A5AllAerialInwardCoordinates31 F ha U j
      have hg := cf31A5AllAerialAmbientRawDoubled_outsideGap31 F h ha y hAll j z
      rw [cf31A5AllAerialAmbientRawDoubled_first31 F h ha y hAll z] at hg
      change (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inr (.inr j.val))).1 -
        q = (-1:ℝ)^F.before at hg
      apply Prod.ext
      · change (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inr (.inr j.val))).1 =
          q-Ls*(U.air 0).1+Ls*U.real j.val
        calc
          _ = (-1:ℝ)^F.before+q := sub_eq_iff_eq_add.mp hg
          _ = q-Ls*(U.air 0).1+Ls*U.real j.val := by rw [← haff]; ring
      · simp only [cf31A5AllAerialAmbientRawDoubled31,dif_neg j.property,cf31DoubleOpenPoint]
        change 0 = (0:ℝ)+Ls*0
        rw [mul_zero,zero_add]

#print axioms cf31A5AllAerialInwardRawDoubled_affine31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
