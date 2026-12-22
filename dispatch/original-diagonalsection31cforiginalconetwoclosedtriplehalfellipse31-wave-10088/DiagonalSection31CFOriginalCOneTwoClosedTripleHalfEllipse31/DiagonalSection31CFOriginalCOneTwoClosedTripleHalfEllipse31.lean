import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoClosedTripleEquations31
import Batteries.Tactic.OpenPrivate

/-! The actual three-label factor lies in the upper half of its
moment-one ellipse and its displayed signed gap and height recover
all three original slots. The nonnegative height is a closed
inequality inherited from the literal positive open configurations,
not a choice of sign for the square root in a replacement chart. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31COneTwoTripleSlotSum31
  from HigherReconstruction.DiagonalSection31CFOriginalCOneTwoClosedTripleEquations31

theorem cf31COneTwoTripleDirection_height_nonneg31 (j : Fin 2)
    (w : CF31ARRTWEllipsoidProduct31 0 2) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    0 ≤ (cf31COneTwoTripleDirection31 j w).2 := by
  let T := cf31COneTwoTriple31 j
  let h (w : CF31ARRTWEllipsoidProduct31 0 2) :=
    ((w T).val (cf31COneTwoTripleUpper31 j)).2
  have hval : Continuous (Subtype.val : CF31ARRTWEllipsoid (↥T.val) → ↥T.val → ℝ × ℝ) := by
    change Continuous (Subtype.val : {z : ↥T.val → ℝ × ℝ //
      (∑ k, (z k).1) = 0 ∧ (∑ k, (z k).2) = 0 ∧
        (∑ k, ((z k).1^2+(z k).2^2)) = 1} → ↥T.val → ℝ × ℝ)
    exact continuous_subtype_val
  have hc : Continuous h :=
    ((continuous_apply (cf31COneTwoTripleUpper31 j)).comp (hval.comp (continuous_apply T))).snd
  have hC : IsClosed {w : CF31ARRTWEllipsoidProduct31 0 2 | 0 ≤ h w} :=
    isClosed_le continuous_const hc
  have hpos : Set.range (cf31ARRTWOpenEllipsoid31 (b:=0) (m:=2)) ⊆
      {w : CF31ARRTWEllipsoidProduct31 0 2 | 0 ≤ h w} := by
    rintro _ ⟨U,rfl⟩
    let P := cf31ARRTWOpenCentred U
    let z := cf31DoubleOpenPoint P
    let R := cf31ARRTWClusterRadius31 T.val z
    have hR : 0 < R := cf31ARRTWClusterRadius_pos31 T.val T.property z
      (cf31DoubleOpenPoint_injective P)
    have h₀ : (cf31ARRTWClusterCenter31 T.val z).2 = 0 := by
      have hsum : (∑ i : ↥T.val, (z i.val).2) = 0 := by
        rw [cf31COneTwoTripleSlotSum31 j]
        change (P.air 0).2+(-(P.air 0).2+(0:ℝ)) = 0
        linarith
      have hadd := Finset.sum_attach T.val (fun i => (z i).2)
      have hsum' : (∑ i ∈ T.val, (z i).2) = 0 := hadd.symm.trans hsum
      change (∑ i ∈ T.val, (z i).2) / (T.val.card : ℝ) = 0
      rw [hsum',zero_div]
    have e := congrArg Prod.snd
      (cf31ARRTWOpenEllipsoid_at31 U T (cf31COneTwoTripleUpper31 j))
    change h (cf31ARRTWOpenEllipsoid31 U) =
      R⁻¹*((P.air 0).2-(cf31ARRTWClusterCenter31 T.val z).2) at e
    change 0 ≤ h (cf31ARRTWOpenEllipsoid31 U)
    rw [e,h₀,sub_zero]
    exact (mul_pos (inv_pos.mpr hR) (P.positive 0)).le
  exact closure_minimal hpos hC hw

theorem cf31COneTwoTripleDirection_slots31 (j : Fin 2)
    (w : CF31ARRTWEllipsoidProduct31 0 2) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    let uv := cf31COneTwoTripleDirection31 j w
    let z := w (cf31COneTwoTriple31 j)
    z.val (cf31COneTwoTripleUpper31 j) = (uv.1/3,uv.2) ∧
    z.val (cf31COneTwoTripleLower31 j) = (uv.1/3,-uv.2) ∧
    z.val (cf31COneTwoTripleGround31 j) = (-2*uv.1/3,0) := by
  intro uv z
  let N := cf31COneTwoTripleUpper31 j
  let S := cf31COneTwoTripleLower31 j
  let Q := cf31COneTwoTripleGround31 j
  let a := (z.val N).1
  let g := (z.val Q).1
  have es : z.val S = bar (z.val N) := cf31COneTwoTriple_lowerRead31 j w hw
  have eg : (z.val Q).2 = 0 := cf31COneTwoTriple_groundReal31 j w hw
  have h := (cf31COneTwoTripleSlotSum31 j (fun i => (z.val i).1)).symm.trans z.property.1
  change (z.val N).1 + ((z.val S).1+(z.val Q).1) = 0 at h
  rw [es] at h
  change a+(a+g) = 0 at h
  have eh : a = uv.1/3 := by
    change a = (a-g)/3
    linarith only [h]
  have eq : g = -2*uv.1/3 := by
    change g = -2*(a-g)/3
    linarith only [h]
  have ep : z.val N = (uv.1/3,uv.2) := Prod.ext eh rfl
  exact ⟨ep, es.trans (congrArg bar ep), Prod.ext eq eg⟩

#print axioms cf31COneTwoTripleDirection_height_nonneg31
#print axioms cf31COneTwoTripleDirection_slots31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
