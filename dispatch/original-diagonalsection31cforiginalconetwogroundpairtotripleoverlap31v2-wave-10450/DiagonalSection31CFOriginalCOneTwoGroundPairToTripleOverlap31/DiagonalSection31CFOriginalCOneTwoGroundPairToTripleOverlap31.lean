import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairTripleOverlapHeight31
import Mathlib.Tactic.NormNum

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundPairToTripleRadius31 (j : Fin 2)
    (p : CF31COneTwoGroundPairCollarParameter31) : ℝ :=
  let a := cf31COneTwoGroundPairCollarValue31 p.1 p.2.1 p.2.2
  cf31COneTwoTripleRadius31 (cf31COneTwoParentDelta31 j a.1 a.2.2) a.2.1

def cf31COneTwoGroundPairToTripleCos31 (j : Fin 2)
    (p : CF31COneTwoGroundPairCollarParameter31) : ℝ :=
  let a := cf31COneTwoGroundPairCollarValue31 p.1 p.2.1 p.2.2
  (cf31COneTwoParentDelta31 j a.1 a.2.2 / cf31COneTwoGroundPairToTripleRadius31 j p) /
    Real.sqrt (3/2:ℝ)

def cf31COneTwoGroundPairToTriple31 (j : Fin 2)
    (p : CF31COneTwoGroundPairCollarParameter31) : ℝ × ℝ :=
  (cf31COneTwoGroundPairToTripleRadius31 j p,
    Real.arccos (cf31COneTwoGroundPairToTripleCos31 j p))

theorem cf31COneTwoGroundPairToTriple_radius_cos_read31 (j : Fin 2)
    (p : cf31COneTwoGroundPairCollarTarget31)
    (ht : (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val ∈
      cf31COneTwoTripleChartSource31 j) :
    let w := (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val
    let z := cf31COneTwoOriginalAngleChart31 j ⟨w,ht⟩
    cf31COneTwoGroundPairToTripleRadius31 j p.val = z.val.1 ∧
      cf31COneTwoGroundPairToTripleCos31 j p.val = Real.cos z.val.2 := by
  intro w z
  have E := cf31COneTwoOriginalAngleChart_ambientRead31 j z
  have ew : (cf31COneTwoOriginalAngleChart31 j).symm z =
      (⟨w,ht⟩ : cf31COneTwoTripleChartSource31 j) :=
    (cf31COneTwoOriginalAngleChart31 j).symm_apply_apply _
  have hD : cf31COneTwoParentD31 ((cf31COneTwoOriginalAngleChart31 j).symm z).val.val < 1/3 := by
    rw [ew]
    exact (cf31COneTwoGroundPairCollarHomeomorph31.symm p).property
  have hp := cf31COneTwoGroundPairTripleOverlap_height_pos31 j z hD
  rw [ew] at E hp
  have eR : cf31COneTwoActualTripleScale31 j w.val = z.val.1 :=
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.2.2) E
  have eu : (cf31COneTwoTripleDirection31 j w.val).1 =
      cf31COneTwoCollarEllipseU31 z.val.2 :=
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.2.1.1) E
  have F := cf31COneTwoGroundPairCollarHomeomorph_nativeRead31 p
  have delta := congrArg (fun q : CF31COneTwoGroundPairParentScalar31 =>
    cf31COneTwoParentDelta31 j q.1 q.2.2) F
  have er := congrArg (fun q : CF31COneTwoGroundPairParentScalar31 =>
    cf31COneTwoTripleRadius31 (cf31COneTwoParentDelta31 j q.1 q.2.2) q.2.1) F
  obtain ⟨hδ,_,hr⟩ := cf31COneTwoActualTripleScale_read31 j w.val w.property
  have e : cf31COneTwoActualTripleScale31 j w.val =
      cf31COneTwoGroundPairToTripleRadius31 j p.val := hr.trans er
  refine ⟨e.symm.trans eR,?_⟩
  have hn : cf31COneTwoActualTripleScale31 j w.val ≠ 0 := by
    rw [hr]
    exact (cf31COneTwoTripleRadius_pos31 _ _ hp).ne'
  have hdiv := (div_eq_iff hn).2 (hδ.trans (mul_comm _ _))
  let a := cf31COneTwoGroundPairCollarValue31 p.val.1 p.val.2.1 p.val.2.2
  change cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val) =
      cf31COneTwoParentDelta31 j a.1 a.2.2 at delta
  change (cf31COneTwoParentDelta31 j a.1 a.2.2 / cf31COneTwoGroundPairToTripleRadius31 j p.val) /
    Real.sqrt (3/2:ℝ) = Real.cos z.val.2
  rw [← delta,← e,hdiv,eu]
  change Real.sqrt (3/2:ℝ)*Real.cos z.val.2/Real.sqrt (3/2:ℝ) = Real.cos z.val.2
  rw [mul_comm]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem cf31COneTwoGroundPairToTriple_read31 (j : Fin 2)
    (p : cf31COneTwoGroundPairCollarTarget31)
    (ht : (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val ∈
      cf31COneTwoTripleChartSource31 j) :
    (cf31COneTwoOriginalAngleChart31 j
      ⟨(cf31COneTwoGroundPairCollarHomeomorph31.symm p).val,ht⟩).val =
      cf31COneTwoGroundPairToTriple31 j p.val := by
  let z := cf31COneTwoOriginalAngleChart31 j
      ⟨(cf31COneTwoGroundPairCollarHomeomorph31.symm p).val,ht⟩
  have h := cf31COneTwoGroundPairToTriple_radius_cos_read31 j p ht
  apply Prod.ext h.1.symm
  change z.val.2 = Real.arccos (cf31COneTwoGroundPairToTripleCos31 j p.val)
  rw [h.2,Real.arccos_cos z.property.1.2.1 z.property.1.2.2]

#print axioms cf31COneTwoGroundPairToTriple_radius_cos_read31
#print axioms cf31COneTwoGroundPairToTriple_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
