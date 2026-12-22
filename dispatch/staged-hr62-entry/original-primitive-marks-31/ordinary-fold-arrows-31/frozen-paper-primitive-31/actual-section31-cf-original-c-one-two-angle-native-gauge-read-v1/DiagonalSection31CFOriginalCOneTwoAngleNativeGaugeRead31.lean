import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleAngleChart31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundGaugeNormalize31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The positive part of the installed original angular collar lands
in the very same frozen ordered ground coordinates after the two
actual gauges. No choice about the derivative of an auxiliary chart,
and no additional global compatibility assumption, enters this read. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoGroundGaugeReadFromNative31 (j : Fin 2) (p : cf31COneTwoAngleChartTarget31 j)
    (hR : 0 < p.val.1) (hV : 0 < cf31COneTwoCollarEllipseV31 p.val.2) :
    let w := ((cf31COneTwoOriginalAngleChart31 j).symm p).val
    ∃ hH : 0 < cf31COneTwoParentH31 w.val,
      ∃ hD : 0 < cf31COneTwoParentD31 w.val,
        let U := cf31COneTwoParentPositiveConfig31 (cf31COneTwoParentX31 w.val)
          (cf31COneTwoParentH31 w.val) (cf31COneTwoParentD31 w.val) hH hD
        let C := (cfNormalizeAffine31 U).val
        (C (.inr 0),C (.inr 1)) =
          cf31COneTwoGroundGaugeToAerial31
            (cf31COneTwoCollarGroundGauge31 (cf31COneTwoGroundSide31 j) (j.val:ℝ) p.val) := by
  intro w
  let r := p.val.1
  let θ := p.val.2
  let u := cf31COneTwoCollarEllipseU31 θ
  let v := cf31COneTwoCollarEllipseV31 θ
  let s := cf31COneTwoGroundSide31 j
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  let d := cf31COneTwoCollarD31 j r u v
  have h := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  have hX : X = cf31COneTwoCollarX31 j r u v := congrArg Prod.fst h
  have hH' : H = r*v := congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.1) h
  have hD' : D = d := congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.1) h
  have hH : 0 < H := by rw [hH']; exact mul_pos hR hV
  have hd : |r*u| < d := p.property.2.2
  have hD : 0 < D := by rw [hD']; exact lt_of_le_of_lt (abs_nonneg _) hd
  refine ⟨hH,hD,?_⟩
  have normalized := cf31COneTwoParentPositive_groundGaugeNormalize31 X H D hH hD
  refine normalized.trans ?_
  apply congrArg cf31COneTwoGroundGaugeToAerial31
  have he := cf31COneTwoCollarEllipseMoment31 θ
  have hEllipseD : d = cf31COneTwoCollarOnEllipseD31 s r u :=
    cf31COneTwoCollarOnEllipseD_read31 s r u v he
  have hdn : d ≠ 0 := (lt_of_le_of_lt (abs_nonneg _) hd).ne'
  have hSide : (s+1)/2=(j.val:ℝ) := by
    unfold s cf31COneTwoGroundSide31
    ring
  apply Prod.ext
  · change (X+D/2)/D = (j.val:ℝ)+(r/cf31COneTwoCollarOnEllipseD31 s r u)*u
    rw [hX,hD',← hEllipseD,← hSide]
    change ((r*u+s*d/2)+d/2)/d = (s+1)/2+(r/d)*u
    field_simp [hdn] <;> ring
  · change H/D = (r/cf31COneTwoCollarOnEllipseD31 s r u)*v
    rw [hH',hD',← hEllipseD]
    ring

#print axioms cf31COneTwoGroundGaugeReadFromNative31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
