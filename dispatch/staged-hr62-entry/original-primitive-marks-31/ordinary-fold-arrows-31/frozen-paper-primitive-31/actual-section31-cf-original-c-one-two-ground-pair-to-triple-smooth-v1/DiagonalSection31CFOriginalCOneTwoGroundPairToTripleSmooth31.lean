import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairToTripleOverlap31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairTripleOverlapAngleInterior31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoInteriorAngle31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundPairToTripleSmooth31 (j : Fin 2)
    (p : CF31COneTwoGroundPairCollarParameter31) : ℝ × ℝ :=
  (cf31COneTwoGroundPairToTripleRadius31 j p,
   cf31COneTwoInteriorAngle31 (cf31COneTwoGroundPairToTripleCos31 j p))

theorem cf31COneTwoGroundPairToTripleSmooth_read31 (j : Fin 2)
    (p : cf31COneTwoGroundPairCollarTarget31)
    (ht : (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val ∈
      cf31COneTwoTripleChartSource31 j) :
    (cf31COneTwoOriginalAngleChart31 j
      ⟨(cf31COneTwoGroundPairCollarHomeomorph31.symm p).val,ht⟩).val =
      cf31COneTwoGroundPairToTripleSmooth31 j p.val := by
  let w := (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val
  let z := cf31COneTwoOriginalAngleChart31 j ⟨w,ht⟩
  have ew : (cf31COneTwoOriginalAngleChart31 j).symm z =
      (⟨w,ht⟩ : cf31COneTwoTripleChartSource31 j) :=
    (cf31COneTwoOriginalAngleChart31 j).symm_apply_apply _
  have hD : cf31COneTwoParentD31 ((cf31COneTwoOriginalAngleChart31 j).symm z).val.val < 1/3 := by
    rw [ew]
    exact (cf31COneTwoGroundPairCollarHomeomorph31.symm p).property
  have h := cf31COneTwoGroundPairToTriple_radius_cos_read31 j p ht
  have hs := cf31COneTwoGroundPairTripleOverlap_cosInterior31 j z hD
  have hx := cf31COneTwoGroundPairToTriple_read31 j p ht
  refine hx.trans (Prod.ext rfl ?_)
  change Real.arccos (cf31COneTwoGroundPairToTripleCos31 j p.val) =
    cf31COneTwoInteriorAngle31 (cf31COneTwoGroundPairToTripleCos31 j p.val)
  rw [h.2, cf31COneTwoInteriorAngle_read31 _ hs.1 hs.2]

theorem cf31COneTwoGroundPairToTripleSmooth_contDiffAtOverlap31 (j : Fin 2)
    (p : cf31COneTwoGroundPairCollarTarget31)
    (ht : (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val ∈
      cf31COneTwoTripleChartSource31 j) :
    ContDiffAt ℝ ⊤ (cf31COneTwoGroundPairToTripleSmooth31 j) p.val := by
  let w := (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val
  let z := cf31COneTwoOriginalAngleChart31 j ⟨w,ht⟩
  have ew : (cf31COneTwoOriginalAngleChart31 j).symm z =
      (⟨w,ht⟩ : cf31COneTwoTripleChartSource31 j) :=
    (cf31COneTwoOriginalAngleChart31 j).symm_apply_apply _
  have hD : cf31COneTwoParentD31 ((cf31COneTwoOriginalAngleChart31 j).symm z).val.val < 1/3 := by
    rw [ew]
    exact (cf31COneTwoGroundPairCollarHomeomorph31.symm p).property
  have hs := cf31COneTwoGroundPairTripleOverlap_cosInterior31 j z hD
  have hh := cf31COneTwoGroundPairTripleOverlap_height_pos31 j z hD
  rw [ew] at hh
  have E := cf31COneTwoGroundPairCollarHomeomorph_nativeRead31 p
  let C := CF31COneTwoGroundPairCollarParameter31
  let N (q : C) := 1-q.1^2/2
  let O : Set C := {q | 0<N q}
  have hn : ContDiff ℝ ⊤ N := contDiff_const.sub ((contDiff_fst.pow 2).div_const 2)
  have ho : IsOpen O := isOpen_lt continuous_const hn.continuous
  have eD : cf31COneTwoParentD31 w.val = p.val.1 :=
    congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => q.2.2) E
  have hDp : p.val.1 < 1/3 := eD ▸ (show cf31COneTwoParentD31 w.val < 1/3
    from (cf31COneTwoGroundPairCollarHomeomorph31.symm p).property)
  have hDn : 0 ≤ p.val.1 := eD ▸ (cf31COneTwoParent_spherical31 w.val w.property).2.1
  have hNp : p.val ∈ O := by
    change 0 < 1-p.val.1^2/2
    have h := pow_le_pow_left₀ hDn hDp.le 2
    linarith only [h]
  have hq : ContDiffAt ℝ ⊤ (fun q => Real.sqrt (N q)) p.val :=
    (hn.contDiffOn.sqrt (fun q hq => (show 0 < N q from hq).ne')).contDiffAt (ho.mem_nhds hNp)
  have hd : ContDiffAt ℝ ⊤ (fun q : C => q.1) p.val := contDiff_fst.contDiffAt
  have hu : ContDiffAt ℝ ⊤ (fun q : C => q.2.1) p.val :=
    contDiff_fst.contDiffAt.comp p.val contDiff_snd.contDiffAt
  have hv : ContDiffAt ℝ ⊤ (fun q : C => q.2.2) p.val :=
    contDiff_snd.contDiffAt.comp p.val contDiff_snd.contDiffAt
  let Dlt (q : C) := Real.sqrt (N q)*q.2.1 - cf31COneTwoGroundSide31 j*q.1/2
  let H (q : C) := Real.sqrt (N q)*q.2.2
  let R (q : C) := (2/3:ℝ)*(Dlt q)^2+2*(H q)^2
  have hdel : ContDiffAt ℝ ⊤ Dlt p.val :=
    (hq.mul hu).sub ((contDiffAt_const.mul hd).div_const 2)
  have hH : ContDiffAt ℝ ⊤ H p.val := hq.mul hv
  have hR : ContDiffAt ℝ ⊤ R p.val :=
    (contDiffAt_const.mul (hdel.pow 2)).add (contDiffAt_const.mul (hH.pow 2))
  have eH : cf31COneTwoParentH31 w.val = H p.val :=
    congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => q.2.1) E
  have hHp : 0 < H p.val := eH ▸ hh
  have hRp : 0 < R p.val :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_pos (by norm_num) (sq_pos_of_ne_zero hHp.ne'))
  have hr : ContDiffAt ℝ ⊤ (cf31COneTwoGroundPairToTripleRadius31 j) p.val :=
    hR.sqrt hRp.ne'
  have hcp : ContDiffAt ℝ ⊤ (cf31COneTwoGroundPairToTripleCos31 j) p.val :=
    (hdel.div hr (Real.sqrt_pos.mpr hRp).ne').div_const _
  have hc := (cf31COneTwoGroundPairToTriple_radius_cos_read31 j p ht).2
  have hi : ContDiffAt ℝ ⊤ cf31COneTwoInteriorAngle31
      (cf31COneTwoGroundPairToTripleCos31 j p.val) := by
    rw [hc]
    exact cf31COneTwoInteriorAngle_contDiffAt31 _ hs.1 hs.2
  exact hr.prodMk (hi.comp p.val hcp)

#print axioms cf31COneTwoGroundPairToTripleSmooth_read31
#print axioms cf31COneTwoGroundPairToTripleSmooth_contDiffAtOverlap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end