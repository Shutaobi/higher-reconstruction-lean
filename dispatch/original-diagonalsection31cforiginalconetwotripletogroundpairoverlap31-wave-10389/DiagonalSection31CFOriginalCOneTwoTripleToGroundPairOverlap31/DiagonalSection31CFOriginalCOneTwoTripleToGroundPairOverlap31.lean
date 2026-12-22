import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairCollar31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleAngleChart31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! One exact forward smooth overlap on the same compact carrier:
original invariant-triple angle coordinates to the original
ground-pair collar's upper ellipse coordinates. There is no use of
arccos at either neighboring zero-height corner, and no claim about
the reverse smooth overlap or the full six-face atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoTripleToGroundPair31 (j : Fin 2) (p : ℝ × ℝ) :
    CF31COneTwoGroundPairCollarParameter31 :=
  let r := p.1
  let u := cf31COneTwoCollarEllipseU31 p.2
  let v := cf31COneTwoCollarEllipseV31 p.2
  cf31COneTwoGroundPairCollarFromParent31 (cf31COneTwoCollarX31 j r u v,r*v,
    cf31COneTwoCollarD31 j r u v)

theorem cf31COneTwoTripleToGroundPair_read31 (j : Fin 2)
    (p : cf31COneTwoAngleChartTarget31 j)
    (hD : let w := ((cf31COneTwoOriginalAngleChart31 j).symm p).val
      cf31COneTwoParentD31 w.val < 1/3) :
    let w := ((cf31COneTwoOriginalAngleChart31 j).symm p).val
    (cf31COneTwoGroundPairCollarHomeomorph31 ⟨w,hD⟩).val =
      cf31COneTwoTripleToGroundPair31 j p.val := by
  intro w
  let q : cf31COneTwoGroundPairCollarTarget31 :=
    cf31COneTwoGroundPairCollarHomeomorph31 ⟨w,hD⟩
  have e := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  have eq : cf31COneTwoGroundPairParentRead31 w =
      cf31COneTwoGroundPairCollarValue31 q.val.1 q.val.2.1 q.val.2.2 := by
    have a := cf31COneTwoGroundPairCollarHomeomorph_nativeRead31 q
    have hEq : cf31COneTwoGroundPairCollarHomeomorph31.symm q =
        (⟨w,hD⟩ : cf31COneTwoGroundPairChartSource31) :=
      cf31COneTwoGroundPairCollarHomeomorph31.symm_apply_apply ⟨w,hD⟩
    rw [hEq] at a
    exact a
  have hBack : cf31COneTwoGroundPairCollarFromParent31
      (cf31COneTwoGroundPairCollarValue31 q.val.1 q.val.2.1 q.val.2.2) = q.val :=
    congrArg Subtype.val (cf31COneTwoGroundPairScalarCollarHomeomorph31.apply_symm_apply q)
  let V : CF31COneTwoCollarScalar31 → CF31COneTwoGroundPairParentScalar31 :=
    fun q => (q.1,q.2.1,q.2.2.1)
  have e' : cf31COneTwoGroundPairParentRead31 w =
      (cf31COneTwoCollarX31 j p.val.1 (cf31COneTwoCollarEllipseU31 p.val.2)
        (cf31COneTwoCollarEllipseV31 p.val.2),
       p.val.1*cf31COneTwoCollarEllipseV31 p.val.2,
       cf31COneTwoCollarD31 j p.val.1 (cf31COneTwoCollarEllipseU31 p.val.2)
        (cf31COneTwoCollarEllipseV31 p.val.2)) :=
    congrArg V e
  calc
    q.val = cf31COneTwoGroundPairCollarFromParent31
        (cf31COneTwoGroundPairCollarValue31 q.val.1 q.val.2.1 q.val.2.2) := hBack.symm
    _ = cf31COneTwoGroundPairCollarFromParent31 (cf31COneTwoGroundPairParentRead31 w) :=
      congrArg cf31COneTwoGroundPairCollarFromParent31 eq.symm
    _ = cf31COneTwoTripleToGroundPair31 j p.val :=
      congrArg cf31COneTwoGroundPairCollarFromParent31 e'

theorem cf31COneTwoTripleToGroundPair_contDiffAt31 (j : Fin 2) (p : ℝ × ℝ)
    (hR : 0 < cf31COneTwoCollarRadicand31 p.1 (cf31COneTwoCollarEllipseU31 p.2)
      (cf31COneTwoCollarEllipseV31 p.2))
    (hN : 0 < 1-(cf31COneTwoCollarD31 j p.1 (cf31COneTwoCollarEllipseU31 p.2)
      (cf31COneTwoCollarEllipseV31 p.2))^2/2) :
    ContDiffAt ℝ ⊤ (cf31COneTwoTripleToGroundPair31 j) p := by
  let s := cf31COneTwoGroundSide31 j
  let u (z : ℝ × ℝ) := cf31COneTwoCollarEllipseU31 z.2
  let v (z : ℝ × ℝ) := cf31COneTwoCollarEllipseV31 z.2
  let R (z : ℝ × ℝ) := cf31COneTwoCollarRadicand31 z.1 (u z) (v z)
  let Ds (z : ℝ × ℝ) := cf31COneTwoCollarD31 j z.1 (u z) (v z)
  let Xs (z : ℝ × ℝ) := cf31COneTwoCollarX31 j z.1 (u z) (v z)
  let Hs (z : ℝ × ℝ) := z.1*(v z)
  let N (z : ℝ × ℝ) := 1-(Ds z)^2/2
  let P : Set (ℝ × ℝ) := {z | 0 < R z ∧ 0 < N z}
  have hu : ContDiff ℝ ⊤ u := contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)
  have hv : ContDiff ℝ ⊤ v := contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)
  have hx : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => z.1) := contDiff_fst
  have hdu : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => z.1*u z) := hx.mul hu
  have hH : ContDiff ℝ ⊤ Hs := hx.mul hv
  have hR' : ContDiff ℝ ⊤ R := by
    change ContDiff ℝ ⊤ (fun z : ℝ × ℝ => 3-2*(z.1*u z)^2-6*(Hs z)^2)
    exact (contDiff_const.sub (contDiff_const.mul (hdu.pow 2))).sub
      (contDiff_const.mul (hH.pow 2))
  have hDC : Continuous Ds := by
    change Continuous (fun z : ℝ × ℝ => (2/3:ℝ)*(-s*(z.1*u z)+Real.sqrt (R z)))
    exact continuous_const.mul ((continuous_const.mul hdu.continuous).add
      (Real.continuous_sqrt.comp hR'.continuous))
  have hNC : Continuous N := continuous_const.sub ((hDC.pow 2).div_const 2)
  have hP : IsOpen P :=
    (isOpen_lt continuous_const hR'.continuous).inter (isOpen_lt continuous_const hNC)
  have hp : p ∈ P := ⟨hR,hN⟩
  have hSq : ContDiffOn ℝ ⊤ (fun z => Real.sqrt (R z)) P :=
    hR'.contDiffOn.sqrt (fun z hz => (show 0 < R z from hz.1).ne')
  have hD : ContDiffOn ℝ ⊤ Ds P := by
    change ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ => (2/3:ℝ)*(-s*(z.1*u z)+Real.sqrt (R z))) P
    exact contDiff_const.contDiffOn.mul ((contDiff_const.contDiffOn.mul hdu.contDiffOn).add hSq)
  have hX : ContDiffOn ℝ ⊤ Xs P :=
    hdu.contDiffOn.add ((contDiff_const.contDiffOn.mul hD).div_const 2)
  have hNo : ContDiffOn ℝ ⊤ N P := contDiff_const.contDiffOn.sub ((hD.pow 2).div_const 2)
  have hQ : ContDiffOn ℝ ⊤ (fun z => Real.sqrt (N z)) P :=
    hNo.sqrt (fun z hz => (show 0 < N z from hz.2).ne')
  have hq (z : ℝ × ℝ) (hz : z ∈ P) : Real.sqrt (N z) ≠ 0 :=
    (Real.sqrt_pos.mpr hz.2).ne'
  have h : ContDiffOn ℝ ⊤ (cf31COneTwoTripleToGroundPair31 j) P :=
    hD.prodMk ((hX.fun_div hQ hq).prodMk (hH.contDiffOn.fun_div hQ hq))
  exact h.contDiffAt (hP.mem_nhds hp)

theorem cf31COneTwoTripleToGroundPair_contDiffAtOverlap31 (j : Fin 2)
    (p : cf31COneTwoAngleChartTarget31 j)
    (hD : let w := ((cf31COneTwoOriginalAngleChart31 j).symm p).val
      cf31COneTwoParentD31 w.val < 1/3) :
    ContDiffAt ℝ ⊤ (cf31COneTwoTripleToGroundPair31 j) p.val := by
  let w := ((cf31COneTwoOriginalAngleChart31 j).symm p).val
  have hd : cf31COneTwoParentD31 w.val < 1/3 := hD
  have e := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  have ed : cf31COneTwoParentD31 w.val =
      cf31COneTwoCollarD31 j p.val.1 (cf31COneTwoCollarEllipseU31 p.val.2)
        (cf31COneTwoCollarEllipseV31 p.val.2) := congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.1) e
  have hn : 0 ≤ cf31COneTwoParentD31 w.val := (cf31COneTwoParent_spherical31 w.val w.property).2.1
  have hsq : (cf31COneTwoParentD31 w.val)^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hn hd.le 2
  refine cf31COneTwoTripleToGroundPair_contDiffAt31 j p.val p.property.2.1 ?_
  rw [← ed]
  linarith only [hsq]

#print axioms cf31COneTwoTripleToGroundPair_read31
#print axioms cf31COneTwoTripleToGroundPair_contDiffAtOverlap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
