import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapChartInverse31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleAngleChart31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The forward overlap in the same original compact chamber. The native
gap chart divides by the actual ordered ground separation, positive on
its overlap with the marked triple. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoTripleToAerialGap31 (j : Fin 2) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := p.1
  let u := cf31COneTwoCollarEllipseU31 p.2
  let v := cf31COneTwoCollarEllipseV31 p.2
  cf31COneTwoAerialGapOfParent31
    (cf31COneTwoCollarX31 j r u v, r*v, cf31COneTwoCollarD31 j r u v)

theorem cf31COneTwoTripleToAerialGap_read31 (i : Fin 3) (j : Fin 2)
    (p : cf31COneTwoAngleChartTarget31 j)
    (h : ((cf31COneTwoOriginalAngleChart31 j).symm p).val ∈
      cf31COneTwoAerialGapSource31 i) :
    ((cf31COneTwoAerialGapChartHomeomorph31 i)
      ⟨((cf31COneTwoOriginalAngleChart31 j).symm p).val,h⟩).val =
      cf31COneTwoTripleToAerialGap31 j p.val := by
  have E := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  exact congrArg (fun q : CF31COneTwoCollarScalar31 =>
    cf31COneTwoAerialGapOfParent31 (q.1,q.2.1,q.2.2.1)) E

theorem cf31COneTwoTripleToAerialGap_contDiffAtOverlap31 (i : Fin 3) (j : Fin 2)
    (p : cf31COneTwoAngleChartTarget31 j)
    (h : ((cf31COneTwoOriginalAngleChart31 j).symm p).val ∈
      cf31COneTwoAerialGapSource31 i) :
    ContDiffAt ℝ ⊤ (cf31COneTwoTripleToAerialGap31 j) p.val := by
  let s := cf31COneTwoGroundSide31 j
  let u (z : ℝ × ℝ) := cf31COneTwoCollarEllipseU31 z.2
  let v (z : ℝ × ℝ) := cf31COneTwoCollarEllipseV31 z.2
  let R (z : ℝ × ℝ) := cf31COneTwoCollarRadicand31 z.1 (u z) (v z)
  let Ds (z : ℝ × ℝ) := cf31COneTwoCollarD31 j z.1 (u z) (v z)
  let Xs (z : ℝ × ℝ) := cf31COneTwoCollarX31 j z.1 (u z) (v z)
  let Hs (z : ℝ × ℝ) := z.1*(v z)
  have hu : ContDiff ℝ ⊤ u := contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)
  have hv : ContDiff ℝ ⊤ v := contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)
  have h₁ : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => z.1) := contDiff_fst
  have hdu : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => z.1*u z) := h₁.mul hu
  have hH : ContDiff ℝ ⊤ Hs := h₁.mul hv
  have hR : ContDiff ℝ ⊤ R := by
    change ContDiff ℝ ⊤ (fun z : ℝ × ℝ => 3-2*(z.1*u z)^2-6*(Hs z)^2)
    exact (contDiff_const.sub (contDiff_const.mul (hdu.pow 2))).sub
      (contDiff_const.mul (hH.pow 2))
  let O : Set (ℝ × ℝ) := {z | 0 < R z}
  have ho : IsOpen O := isOpen_lt continuous_const hR.continuous
  have hp : p.val ∈ O := p.property.2.1
  have hSq : ContDiffAt ℝ ⊤ (fun z => Real.sqrt (R z)) p.val :=
    (hR.contDiffOn.sqrt (fun z hz => (show 0 < R z from hz).ne')).contDiffAt (ho.mem_nhds hp)
  have hD : ContDiffAt ℝ ⊤ Ds p.val := by
    change ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => (2/3:ℝ)*(-s*(z.1*u z)+Real.sqrt (R z))) p.val
    exact contDiffAt_const.mul ((contDiffAt_const.mul hdu.contDiffAt).add hSq)
  have hX : ContDiffAt ℝ ⊤ Xs p.val :=
    hdu.contDiffAt.add ((contDiffAt_const.mul hD).div_const 2)
  have E := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  have eD : cf31COneTwoParentD31 ((cf31COneTwoOriginalAngleChart31 j).symm p).val.val =
      Ds p.val := congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.1) E
  have hd : Ds p.val ≠ 0 := eD ▸ (show 0 < cf31COneTwoParentD31
    ((cf31COneTwoOriginalAngleChart31 j).symm p).val.val from h.1).ne'
  exact ((hX.div hD hd).add contDiffAt_const).prodMk (hH.contDiffAt.div hD hd)

#print axioms cf31COneTwoTripleToAerialGap_read31
#print axioms cf31COneTwoTripleToAerialGap_contDiffAtOverlap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
