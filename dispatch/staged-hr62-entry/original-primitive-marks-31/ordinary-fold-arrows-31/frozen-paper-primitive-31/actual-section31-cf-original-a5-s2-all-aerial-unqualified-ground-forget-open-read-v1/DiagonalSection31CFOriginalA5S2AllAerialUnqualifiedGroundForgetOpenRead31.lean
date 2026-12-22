import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimGroundForget31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2ReducedGroundCollarRows31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedGroundForgetCoordinate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenEllipsoidRawRead31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual one-ground forgetful on the inward part of the no-Clean
original S₂ collar equals the true reduced 3051 collar in its signed
normal coordinate. Equality is on the whole labelled ellipsoid
product, not just on its harmonic phase or one pair factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5UnqualifiedGroundForgetRank31 (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) : Fin 2 :=
  ⟨F.before,(cf31A5OriginalTwoGround_exactRanks31 F hTwo j).1⟩

theorem cf31A5UnqualifiedGroundForget_sameOpenEllipsoid31
    (hTwo : m-F.grounds.card+1 = 2) (e : ↥G.arcs)
    (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5OriginalUnqualifiedGapOpen31 F) (hr : 0 < z.val.2)
    (hz : z.val ∈ cf31A5UnqualifiedGroundForgetDomain31 F ha hAll e.val.1 j) :
    let U := cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll z hr
    let l := cf31A5UnqualifiedGroundForgetRank31 F hTwo j
    let t := cf31A5UnqualifiedGroundForgetNormal31 F ha hAll e.val.1 j z.val
    let ht : 0 < t := cf31A5UnqualifiedGroundForgetNormal_inward_pos31 F ha hAll e.val.1 j z hr hz
    cf31ARRTWOpenEllipsoid31 (cf31ARRTWCodimGroundOpen31 e j.val U) =
      cf31ARRTWOpenEllipsoid31 (cf31A5ReducedGroundCollarInward31 l t ht) := by
  intro U l t ht
  let S := cf31ARRTWCodimGroundOpen31 e j.val U
  let T := cf31A5ReducedGroundCollarInward31 l t ht
  let p := U.air e.val.1
  let q := U.real j.val
  let ε : ℝ := (-1:ℝ)^l.val
  let d := cf31A5UnqualifiedGroundForgetGap31 F ha hAll e.val.1 j z.val
  let c : ℝ × ℝ := ((l.val : ℝ)-d⁻¹*p.1,(0:ℝ))
  have hd : 0 < d := hz
  have ev : cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val = cf31DoubleOpenPoint U :=
    cf31A5OriginalUnqualifiedRawDoubled_inwardRead31 F ha hAll z hr
  have ed : d = ε*(q-p.1) := by
    change ε*((cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val (.inr (.inr j.val))).1 -
      (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val (.inl e.val.1)).1) = _
    rw [ev]
    rfl
  have et : t = p.2/d := by
    change (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val (.inl e.val.1)).2/d = _
    rw [ev]
    rfl
  have ee : ε*ε = 1 := by
    change ((-1:ℝ)^l.val)*((-1:ℝ)^l.val) = 1
    rw [← pow_two,← pow_mul,Nat.mul_comm l.val 2,pow_mul]
    norm_num
  have eg : d⁻¹*(q-p.1) = ε := by
    have h : q-p.1 = d*ε := by
      rw [ed,mul_comm ε (q-p.1),mul_assoc,ee,mul_one]
    rw [h,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
  have hpositions : cf31DoubleOpenPoint T = (fun i => c+d⁻¹ • cf31DoubleOpenPoint S i) := by
    funext i
    rcases i with i | (i | i)
    · change T.air i = c+d⁻¹ • p
      rw [show T.air i = ((l.val:ℝ),t) from cf31A5ReducedGroundCollarAir31 l t ht i,et]
      apply Prod.ext
      · change (l.val:ℝ) = (l.val:ℝ)-d⁻¹*p.1+d⁻¹*p.1
        ring
      · change p.2/d = 0+d⁻¹*p.2
        rw [zero_add,div_eq_mul_inv,mul_comm p.2]
    · change bar (T.air i) = c+d⁻¹ • bar p
      rw [show T.air i = ((l.val:ℝ),t) from cf31A5ReducedGroundCollarAir31 l t ht i,et]
      apply Prod.ext
      · change (l.val:ℝ) = (l.val:ℝ)-d⁻¹*p.1+d⁻¹*p.1
        ring
      · change -(p.2/d) = 0+d⁻¹*(-p.2)
        rw [zero_add,mul_neg,div_eq_mul_inv,mul_comm p.2]
    · change (T.real i,(0:ℝ)) = c+d⁻¹ • (q,(0:ℝ))
      rw [show T.real i = (l.val:ℝ)+ε from cf31A5ReducedGroundCollarGround31 l t ht i]
      apply Prod.ext
      · change (l.val:ℝ)+ε = (l.val:ℝ)-d⁻¹*p.1+d⁻¹*q
        rw [← eg]
        ring
      · change (0:ℝ) = 0+d⁻¹*0
        rw [mul_zero,add_zero]
  funext B
  apply Subtype.ext
  funext i
  change (cf31ARRTWOpenEllipsoid31 S B).val i = (cf31ARRTWOpenEllipsoid31 T B).val i
  rw [cf31ARRTWOpenEllipsoid_rawRead31,cf31ARRTWOpenEllipsoid_rawRead31,hpositions]
  exact (cf31ARRTWClusterShape_affine31 B.val (cf31DoubleOpenPoint S) c d⁻¹
    ⟨i.val,i.property⟩ (inv_pos.mpr hd) i.val).symm

#print axioms cf31A5UnqualifiedGroundForget_sameOpenEllipsoid31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
