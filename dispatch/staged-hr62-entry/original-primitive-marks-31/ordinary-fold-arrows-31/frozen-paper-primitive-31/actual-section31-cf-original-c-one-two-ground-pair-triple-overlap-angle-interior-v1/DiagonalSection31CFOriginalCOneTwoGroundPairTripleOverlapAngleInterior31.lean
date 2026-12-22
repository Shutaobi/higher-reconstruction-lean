import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairTripleOverlapHeight31
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoGroundPairTripleOverlap_cosInterior31 (j : Fin 2)
    (p : cf31COneTwoAngleChartTarget31 j)
    (hD : cf31COneTwoParentD31 ((cf31COneTwoOriginalAngleChart31 j).symm p).val.val < 1/3) :
    -1 < Real.cos p.val.2 ∧ Real.cos p.val.2 < 1 := by
  have hH := cf31COneTwoGroundPairTripleOverlap_height_pos31 j p hD
  have E := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  have eH : cf31COneTwoParentH31 ((cf31COneTwoOriginalAngleChart31 j).symm p).val.val =
      p.val.1*cf31COneTwoCollarEllipseV31 p.val.2 :=
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.1) E
  rw [eH] at hH
  have hr : 0 ≤ p.val.1 := p.property.1.1
  have hb : 0 ≤ Real.sqrt (1/2:ℝ) := Real.sqrt_nonneg _
  have hs : 0 < Real.sin p.val.2 := by
    by_contra! hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos hr (mul_nonpos_of_nonneg_of_nonpos hb hn)
    exact (not_lt_of_ge hbad) hH
  have hsq := sq_pos_of_ne_zero hs.ne'
  have he := Real.sin_sq_add_cos_sq p.val.2
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ -Real.cos p.val.2 by linarith only [h]) 2
    nlinarith only [hsq,he,hh]
  · by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
    nlinarith only [hsq,he,hh]

#print axioms cf31COneTwoGroundPairTripleOverlap_cosInterior31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end