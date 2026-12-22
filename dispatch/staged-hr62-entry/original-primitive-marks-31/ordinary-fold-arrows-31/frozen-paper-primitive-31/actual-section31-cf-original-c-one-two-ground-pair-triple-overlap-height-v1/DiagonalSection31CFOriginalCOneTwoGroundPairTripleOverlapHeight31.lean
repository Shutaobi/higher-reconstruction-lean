import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleToGroundPairOverlap31
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The ordered ground-pair/triple overlap never meets the two
zero-height angle endpoints. The claim uses the literal ground gap
and the original parent ellipsoid, not a re-normalized sphere. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoGroundPairTripleOverlap_height_pos31 (j : Fin 2)
    (p : cf31COneTwoAngleChartTarget31 j)
    (hD : cf31COneTwoParentD31 ((cf31COneTwoOriginalAngleChart31 j).symm p).val.val < 1/3) :
    0 < cf31COneTwoParentH31 ((cf31COneTwoOriginalAngleChart31 j).symm p).val.val := by
  let w := ((cf31COneTwoOriginalAngleChart31 j).symm p).val
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  let δ := p.val.1*cf31COneTwoCollarEllipseU31 p.val.2
  let s := cf31COneTwoGroundSide31 j
  let d := cf31COneTwoCollarD31 j p.val.1 (cf31COneTwoCollarEllipseU31 p.val.2)
    (cf31COneTwoCollarEllipseV31 p.val.2)
  have E := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  have eX : X = δ+s*d/2 := congrArg (fun q : CF31COneTwoCollarScalar31 => q.1) E
  have eD : D = d := congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.1) E
  have hδ : |δ| < d := p.property.2.2
  have hδ' : |δ| < D := eD.symm ▸ hδ
  have eX' : X = δ+s*D/2 := eX.trans (congrArg (fun t => δ+s*t/2) eD.symm)
  obtain ⟨hH,hDn,he⟩ := cf31COneTwoParent_spherical31 w.val w.property
  change 0 ≤ H at hH
  change 0 ≤ D at hDn
  change X^2+2*H^2+D^2/2=1 at he
  have hs : |s| = 1 := by
    apply le_antisymm
    · by_contra! ht
      have a := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) ht
      rw [← sq,← sq,sq_abs,cf31COneTwoGroundSide_square31 j] at a
      norm_num at a
    · by_contra! ht
      have a := mul_self_lt_mul_self (abs_nonneg s) ht
      rw [← sq,← sq,sq_abs,cf31COneTwoGroundSide_square31 j] at a
      norm_num at a
  have hx : |X| < 1/2 := by
    rw [eX']
    have hb : |s*D/2| = D/2 := by rw [abs_div,abs_mul,hs,abs_of_nonneg hDn,one_mul]; norm_num
    have hp := abs_add_le δ (s*D/2)
    rw [hb] at hp
    change D < 1/3 at hD
    linarith [hp]
  have hx2 : X^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg X) hx.le 2
  have hd2 : D^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hDn hD.le 2
  change 0 < H
  by_contra! h
  have h0 : H = 0 := le_antisymm h hH
  rw [h0] at he
  nlinarith only [he,hx2,hd2]

#print axioms cf31COneTwoGroundPairTripleOverlap_height_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
