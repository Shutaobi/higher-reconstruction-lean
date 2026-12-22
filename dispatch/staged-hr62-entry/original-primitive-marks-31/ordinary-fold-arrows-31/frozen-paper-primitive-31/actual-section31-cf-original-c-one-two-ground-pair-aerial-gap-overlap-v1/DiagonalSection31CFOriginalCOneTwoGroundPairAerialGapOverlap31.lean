import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapChartInverse31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairCollar31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundPairToAerialGap31 (p : CF31COneTwoGroundPairCollarParameter31) : ℝ × ℝ :=
  cf31COneTwoAerialGapOfParent31 (cf31COneTwoGroundPairCollarValue31 p.1 p.2.1 p.2.2)

theorem cf31COneTwoGroundPairToAerialGap_read31 (i : Fin 3)
    (p : cf31COneTwoGroundPairCollarTarget31)
    (hy : (cf31COneTwoGroundPairCollarHomeomorph31.symm p).val ∈
      cf31COneTwoAerialGapSource31 i) :
    ((cf31COneTwoAerialGapChartHomeomorph31 i)
      ⟨(cf31COneTwoGroundPairCollarHomeomorph31.symm p).val,hy⟩).val =
      cf31COneTwoGroundPairToAerialGap31 p.val :=
  congrArg cf31COneTwoAerialGapOfParent31 (cf31COneTwoGroundPairCollarHomeomorph_nativeRead31 p)

theorem cf31COneTwoGroundPairToAerialGap_contDiffAt31
    (p : CF31COneTwoGroundPairCollarParameter31)
    (hd : 0 < p.1) (hN : 0 < 1-p.1^2/2) :
    ContDiffAt ℝ ⊤ cf31COneTwoGroundPairToAerialGap31 p := by
  let N (z : CF31COneTwoGroundPairCollarParameter31) := 1-z.1^2/2
  let O : Set CF31COneTwoGroundPairCollarParameter31 := {z | 0 < N z}
  have h : ContDiff ℝ ⊤ N := contDiff_const.sub ((contDiff_fst.pow 2).div_const 2)
  have ho : IsOpen O := isOpen_lt continuous_const h.continuous
  have hq : ContDiffAt ℝ ⊤ (fun z => Real.sqrt (N z)) p :=
    (h.contDiffOn.sqrt (fun z hz => (show 0 < N z from hz).ne')).contDiffAt (ho.mem_nhds hN)
  have hd' : ContDiffAt ℝ ⊤ (fun z : CF31COneTwoGroundPairCollarParameter31 => z.1) p :=
    contDiff_fst.contDiffAt
  have hu : ContDiffAt ℝ ⊤ (fun z : CF31COneTwoGroundPairCollarParameter31 => z.2.1) p :=
    contDiff_fst.contDiffAt.comp p contDiff_snd.contDiffAt
  have hv : ContDiffAt ℝ ⊤ (fun z : CF31COneTwoGroundPairCollarParameter31 => z.2.2) p :=
    contDiff_snd.contDiffAt.comp p contDiff_snd.contDiffAt
  exact (((hq.mul hu).div hd' hd.ne').add contDiffAt_const).prodMk ((hq.mul hv).div hd' hd.ne')

def cf31COneTwoAerialGapToGroundPair31 (p : ℝ × ℝ) : CF31COneTwoGroundPairCollarParameter31 :=
  cf31COneTwoGroundPairCollarFromParent31 (cf31COneTwoAerialGapParent31 p)

theorem cf31COneTwoAerialGapToGroundPair_read31 (i : Fin 3)
    (p : cf31COneTwoAerialGapTarget31 i)
    (hy : cf31COneTwoParentD31 ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val.val < 1/3) :
    (cf31COneTwoGroundPairCollarHomeomorph31
      ⟨((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val,hy⟩).val =
      cf31COneTwoAerialGapToGroundPair31 p.val := by
  let w := ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val
  let z := cf31COneTwoGroundPairCollarHomeomorph31 ⟨w,hy⟩
  have h := cf31COneTwoGroundPairCollarHomeomorph_nativeRead31 z
  have eh : cf31COneTwoGroundPairCollarHomeomorph31.symm z = ⟨w,hy⟩ :=
    cf31COneTwoGroundPairCollarHomeomorph31.symm_apply_apply ⟨w,hy⟩
  rw [eh] at h
  have ez : cf31COneTwoGroundPairCollarFromParent31
      (cf31COneTwoGroundPairCollarValue31 z.val.1 z.val.2.1 z.val.2.2) = z.val :=
    congrArg Subtype.val (cf31COneTwoGroundPairScalarCollarHomeomorph31.apply_symm_apply z)
  have E := cf31COneTwoAerialGapChartEquiv_nativeRead31 i p
  exact ez.symm.trans (congrArg cf31COneTwoGroundPairCollarFromParent31 (h.symm.trans E))

#print axioms cf31COneTwoGroundPairToAerialGap_read31
#print axioms cf31COneTwoGroundPairToAerialGap_contDiffAt31
#print axioms cf31COneTwoAerialGapToGroundPair_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end