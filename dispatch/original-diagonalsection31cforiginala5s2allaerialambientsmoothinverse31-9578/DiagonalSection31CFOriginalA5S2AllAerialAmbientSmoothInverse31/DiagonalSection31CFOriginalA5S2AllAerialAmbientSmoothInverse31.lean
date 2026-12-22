import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientForwardAndRead31

/-! The same actual two-factor S₂ inverse is smooth on its ordinary
open nonzero denominator locus in the free native retained
coordinates. No square root is differentiated at a zero collision
scale. The inner chart still uses only the literal B slots. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (ha : 0 < F.aerials.card)

private theorem cf31A5AllAerialRawEval_contDiff31 {k : WithTop ℕ∞}
    (S : CF31ARRTWRetainedSubset31 b m) (i : ↥S.val) :
    ContDiff ℝ k (fun w : CF31A5AllAerialRetainedAmbient31 b m => w S i) := by
  have hv : ContDiff ℝ k (fun w : CF31A5AllAerialRetainedAmbient31 b m => w S) :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ k
      (id : CF31A5AllAerialRetainedAmbient31 b m → CF31A5AllAerialRetainedAmbient31 b m))) S
  exact (contDiff_apply ℝ (ℝ × ℝ) i).comp hv

private theorem cf31A5AllAerialAmbientInverseHeight_contDiff31 {k : WithTop ℕ∞} :
    ContDiff ℝ k (cf31A5AllAerialAmbientInverseHeight31 F ha) :=
  (cf31A5AllAerialRawEval_contDiff31 (cf31A5AllAerialInnerBlock31 F)
    (cf31A5AllAerialInnerBlockFirst31 F ha)).snd

private theorem cf31A5AllAerialAmbientInverseFullHeight_contDiff31 {k : WithTop ℕ∞} :
    ContDiff ℝ k (cf31A5AllAerialAmbientInverseFullHeight31 (b:=b) (m:=m)) :=
  (cf31A5AllAerialRawEval_contDiff31 (cf31A5AllAerialFullRetained31 b m)
    (cf31A5AllAerialFullFirst31 b m)).snd

private theorem cf31A5AllAerialAmbientInverseFullGap_contDiff31 {k : WithTop ℕ∞} (j : Fin m) :
    ContDiff ℝ k (cf31A5AllAerialAmbientInverseFullGap31 (b:=b) j) :=
  (cf31A5AllAerialRawEval_contDiff31 (cf31A5AllAerialFullRetained31 b m)
    (cf31A5AllAerialFullOutside31 (b:=b) j)).fst.sub
    (cf31A5AllAerialRawEval_contDiff31 (cf31A5AllAerialFullRetained31 b m)
      (cf31A5AllAerialFullFirst31 b m)).fst

theorem cf31A5AllAerialAmbientInverseDenominators_isOpen31 (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (cf31A5AllAerialAmbientInverseDenominators31 F ha j) :=
  (isOpen_ne_fun (cf31A5AllAerialAmbientInverseHeight_contDiff31 (k:=1) F ha).continuous
    continuous_const).inter
    (isOpen_ne_fun (cf31A5AllAerialAmbientInverseFullGap_contDiff31 (k:=1) (b:=b) j.val).continuous
      continuous_const)

theorem cf31A5AllAerialAmbientInverse_contDiffOn31 {k : WithTop ℕ∞}
    (j : {j : Fin m // j ∉ F.grounds}) :
    ContDiffOn ℝ k (cf31A5AllAerialAmbientInverse31 F ha j)
      (cf31A5AllAerialAmbientInverseDenominators31 F ha j) := by
  let D := cf31A5AllAerialAmbientInverseDenominators31 F ha j
  let B := cf31A5AllAerialInnerBlock31 F
  let L := cf31A5AllAerialInnerBlockFromLabel31 F ha
  let V (i : ↥B.val) (w : CF31A5AllAerialRetainedAmbient31 b m) := w B i
  let H := cf31A5AllAerialAmbientInverseHeight31 F ha
  let J := cf31A5AllAerialAmbientInverseFullGap31 (b:=b) j.val
  have hV (i : ↥B.val) : ContDiff ℝ k (V i) := cf31A5AllAerialRawEval_contDiff31 B i
  have hH : ContDiff ℝ k H := cf31A5AllAerialAmbientInverseHeight_contDiff31 F ha
  have hJ : ContDiff ℝ k J := cf31A5AllAerialAmbientInverseFullGap_contDiff31 j.val
  have hn (w : CF31A5AllAerialRetainedAmbient31 b m) (hw : w ∈ D) : H w ≠ 0 := hw.1
  have hd (w : CF31A5AllAerialRetainedAmbient31 b m) (hw : w ∈ D) : J w ≠ 0 := hw.2
  have hinner : ContDiffOn ℝ k
      (fun w : CF31A5AllAerialRetainedAmbient31 b m => cf31A5AllAerialInnerBlockRead31 F ha (w B)) D := by
    apply contDiffOn_pi.mpr
    intro t
    rcases t with ⟨i,c⟩ | i
    · cases c
      · change ContDiffOn ℝ k (fun w => ((V (L (.inl i.succ)) w).1-(V (L (.inl 0)) w).1)/H w) D
        exact ((hV (L (.inl i.succ))).fst.sub (hV (L (.inl 0))).fst).contDiffOn.fun_div
          hH.contDiffOn hn
      · change ContDiffOn ℝ k (fun w => (V (L (.inl i.succ)) w).2/H w) D
        exact (hV (L (.inl i.succ))).snd.contDiffOn.fun_div hH.contDiffOn hn
    · change ContDiffOn ℝ k (fun w => ((V (L (.inr (.inr i))) w).1-(V (L (.inl 0)) w).1)/H w) D
      exact ((hV (L (.inr (.inr i)))).fst.sub (hV (L (.inl 0))).fst).contDiffOn.fun_div
        hH.contDiffOn hn
  have hnormal : ContDiffOn ℝ k (fun w : CF31A5AllAerialRetainedAmbient31 b m =>
      (-1:ℝ)^F.before * (cf31A5AllAerialAmbientInverseFullHeight31 w / J w)) D :=
    contDiffOn_const.mul
      ((cf31A5AllAerialAmbientInverseFullHeight_contDiff31 (b:=b) (m:=m)).contDiffOn.fun_div
        hJ.contDiffOn hd)
  exact hinner.prodMk hnormal

#print axioms cf31A5AllAerialAmbientInverseDenominators_isOpen31
#print axioms cf31A5AllAerialAmbientInverse_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
