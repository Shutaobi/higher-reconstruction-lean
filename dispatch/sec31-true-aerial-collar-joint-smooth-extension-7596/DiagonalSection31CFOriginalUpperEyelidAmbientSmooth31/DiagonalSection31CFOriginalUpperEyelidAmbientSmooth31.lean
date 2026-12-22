import HigherReconstruction.DiagonalSection31CFOriginalUpperEyelidTangentZero31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! On the same reduced ordered eye set the retained target to i.
The original harmonic phase has an ambient smooth extension at every
(a,0) in this chart. Its two denominators are both positive there.
The signed positive-height side is the original source-aerial side. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

private theorem cf31UpperUnitPhase_smooth (q : ℝ × ℝ) (hq : 0 < radius q) :
    ContDiffAt ℝ ⊤ cf31UnitPhase q := by
  have hrad : ContDiff ℝ ⊤ (radius : ℝ × ℝ → ℝ) :=
    (contDiff_fst.mul contDiff_fst).add (contDiff_snd.mul contDiff_snd)
  have hs : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => Real.sqrt (radius z)) q :=
    hrad.contDiffAt.sqrt hq.ne'
  have hn : Real.sqrt (radius q) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  exact (ContDiffAt.div contDiff_fst.contDiffAt hs hn).prodMk
    (ContDiffAt.div contDiff_snd.contDiffAt hs hn)

theorem cf31UpperEyelid_ambientContDiffAt (a : ℝ) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => cf31HarmonicPairPhase q ((0:ℝ),1)) (a,0) := by
  let q₀ : ℝ × ℝ := (a,0)
  let U : ℝ × ℝ → ℝ × ℝ := fun q => q-((0:ℝ),1)
  let V : ℝ × ℝ → ℝ × ℝ := fun q => bar q-((0:ℝ),1)
  have sb : ContDiff ℝ ⊤ (bar : ℝ × ℝ → ℝ × ℝ) := contDiff_fst.prodMk contDiff_snd.neg
  have su : ContDiff ℝ ⊤ U := contDiff_id.sub contDiff_const
  have sv : ContDiff ℝ ⊤ V := sb.sub contDiff_const
  have eu : U q₀ = (a,-1) := by
    apply Prod.ext
    · exact sub_zero a
    · exact zero_sub (1:ℝ)
  have ev : V q₀ = (a,-1) := by
    apply Prod.ext
    · exact sub_zero a
    · change -(0:ℝ)-1 = -1
      rw [neg_zero,zero_sub]
  have p : 0 < radius ((a,-1) : ℝ × ℝ) := by
    change (0:ℝ) < a*a+(-1)*(-1)
    rw [neg_mul_neg,mul_one]
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) zero_lt_one
  have hu : 0 < radius (U q₀) := by rw [eu]; exact p
  have hv : 0 < radius (V q₀) := by rw [ev]; exact p
  let L := fun q : ℝ × ℝ => cf31UnitPhase (U q)
  let R := fun q : ℝ × ℝ => bar (cf31UnitPhase (V q))
  have hl : ContDiffAt ℝ ⊤ L q₀ :=
    (cf31UpperUnitPhase_smooth (U q₀) hu).comp q₀ su.contDiffAt
  have hr : ContDiffAt ℝ ⊤ R q₀ :=
    sb.contDiffAt.comp q₀ ((cf31UpperUnitPhase_smooth (V q₀) hv).comp q₀ sv.contDiffAt)
  have hl₁ : ContDiffAt ℝ ⊤ (fun q => (L q).1) q₀ := contDiff_fst.contDiffAt.comp q₀ hl
  have hl₂ : ContDiffAt ℝ ⊤ (fun q => (L q).2) q₀ := contDiff_snd.contDiffAt.comp q₀ hl
  have hr₁ : ContDiffAt ℝ ⊤ (fun q => (R q).1) q₀ := contDiff_fst.contDiffAt.comp q₀ hr
  have hr₂ : ContDiffAt ℝ ⊤ (fun q => (R q).2) q₀ := contDiff_snd.contDiffAt.comp q₀ hr
  exact ((hl₁.mul hr₁).sub (hl₂.mul hr₂)).prodMk ((hl₂.mul hr₁).add (hl₁.mul hr₂))

#print axioms cf31UpperEyelid_ambientContDiffAt
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
