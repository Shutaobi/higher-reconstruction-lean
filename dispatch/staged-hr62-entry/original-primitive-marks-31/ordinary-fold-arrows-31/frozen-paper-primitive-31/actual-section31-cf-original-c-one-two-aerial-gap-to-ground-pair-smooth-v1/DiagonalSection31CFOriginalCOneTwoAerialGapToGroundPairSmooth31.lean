import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairAerialGapOverlap31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoAerialGapToGroundPair_contDiffAtOverlap31 (i : Fin 3)
    (p : cf31COneTwoAerialGapTarget31 i)
    (h : cf31COneTwoParentD31 ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val.val < 1/3) :
    ContDiffAt ℝ ⊤ cf31COneTwoAerialGapToGroundPair31 p.val := by
  let q := cf31COneTwoAerialGapQ31
  let Q (z : ℝ × ℝ) := (z.1-1/2)^2+2*z.2^2+1/2
  let O : Set (ℝ × ℝ) := {z | 0<Q z}
  let X (z : ℝ × ℝ) := (z.1-1/2)/q z
  let H (z : ℝ × ℝ) := z.2/q z
  let D (z : ℝ × ℝ) := 1/q z
  let N (z : ℝ × ℝ) := 1-(D z)^2/2
  have hQ : ContDiff ℝ ⊤ Q :=
    (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).add
      contDiff_const
  have ho : IsOpen O := isOpen_lt continuous_const hQ.continuous
  have hp : p.val ∈ O := by
    change 0 < (p.val.1-1/2)^2+2*p.val.2^2+1/2
    nlinarith only [sq_nonneg (p.val.1-(1/2:ℝ)),sq_nonneg p.val.2]
  have hq : ContDiffAt ℝ ⊤ q p.val :=
    (hQ.contDiffOn.sqrt (fun z hz => (show 0 < Q z from hz).ne')).contDiffAt (ho.mem_nhds hp)
  have hqp : 0 < q p.val := cf31COneTwoAerialGapQ_pos31 p.val
  have hX : ContDiffAt ℝ ⊤ X p.val :=
    (contDiff_fst.contDiffAt.sub contDiffAt_const).div hq hqp.ne'
  have hH : ContDiffAt ℝ ⊤ H p.val := contDiff_snd.contDiffAt.div hq hqp.ne'
  have hD : ContDiffAt ℝ ⊤ D p.val := contDiffAt_const.div hq hqp.ne'
  have hdn : 0 ≤ D p.val := (one_div_pos.mpr hqp).le
  have E := cf31COneTwoAerialGapChartEquiv_nativeRead31 i p
  have eD : cf31COneTwoParentD31 ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val.val =
      D p.val := congrArg (fun v : CF31COneTwoGroundPairParentScalar31 => v.2.2) E
  have hdp : D p.val < 1/3 := eD ▸ h
  have hN : ContDiffAt ℝ ⊤ N p.val := contDiffAt_const.sub ((hD.pow 2).div_const 2)
  have hNp : 0 < N p.val := by
    change 0 < 1-(D p.val)^2/2
    have hb := pow_le_pow_left₀ hdn hdp.le 2
    linarith only [hb]
  have hs : ContDiffAt ℝ ⊤ (fun z => Real.sqrt (N z)) p.val := hN.sqrt hNp.ne'
  have hs' : Real.sqrt (N p.val) ≠ 0 := (Real.sqrt_pos.mpr hNp).ne'
  exact hD.prodMk ((hX.div hs hs').prodMk (hH.div hs hs'))

#print axioms cf31COneTwoAerialGapToGroundPair_contDiffAtOverlap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end