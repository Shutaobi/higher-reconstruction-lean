import HigherReconstruction.DiagonalSection31CFOriginalA5S2PositiveAmbientGerm31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialDoubledEndpoint31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The original raw doubled S₂ collar in its existing ambient
first-aerial factor coordinates, with the genuine two-ground outer
factor fixed. The same formula works through zero normal scale,
before normalizing any retained ellipsoid. Reflected labels use the
literal bar of the same upper point. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))

private def cf31A5JointAirIndex31 (hAll : F.aerials = Finset.univ)
    (i : Fin (b+1)) : Fin (F.aerials.card-1+1) :=
  Fin.cast (Nat.sub_add_cancel ha).symm
    ((cfActualRealFaceLabels31 F).ia.symm ⟨i,hAll.symm ▸ Finset.mem_univ i⟩)

private def cf31A5JointGroundIndex31 (i : Fin m) (hi : i ∈ F.grounds) :
    Fin F.grounds.card := (cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩

def cf31A5AllAerialAmbientRawDoubled31 (hAll : F.aerials = Finset.univ)
    (z : CF31A5PositiveAmbient31 F) : CFDoubleLabels31 b m → ℝ × ℝ
  | .inl i =>
      cfAffinePoint31 (cfRealNearCenter31 F h y) z.2
        (aerial z.1 (cf31A5JointAirIndex31 F ha hAll i))
  | .inr (.inl i) =>
      bar (cfAffinePoint31 (cfRealNearCenter31 F h y) z.2
        (aerial z.1 (cf31A5JointAirIndex31 F ha hAll i)))
  | .inr (.inr i) =>
      if hi : i ∈ F.grounds then
        (cfRealNearCenter31 F h y + z.2 * z.1 (.inr (cf31A5JointGroundIndex31 F i hi)),0)
      else ((cfRealFactorPoint31 (cfRealNearOuter31 F h) y
        (.inr (cfRealExactGroundOutside31 F ⟨i,hi⟩))).1,0)

private theorem cf31A5JointAerial_contDiff31 {k : WithTop ℕ∞} {p n : ℕ}
    (i : Fin (p+1)) : ContDiff ℝ k (fun z : Chart ℝ p n => aerial z i) := by
  cases i using Fin.cases with
  | zero =>
    change ContDiff ℝ k (fun _ : Chart ℝ p n => ((0:ℝ),(1:ℝ)))
    exact contDiff_const
  | succ i =>
    change ContDiff ℝ k (fun z : Chart ℝ p n => (z (.inl (i,false)),z (.inl (i,true))))
    exact (contDiff_apply ℝ ℝ (.inl (i,false) : Slot p n)).prodMk
      (contDiff_apply ℝ ℝ (.inl (i,true) : Slot p n))

theorem cf31A5AllAerialAmbientRawDoubled_contDiff31 {k : WithTop ℕ∞}
    (hAll : F.aerials = Finset.univ) (i : CFDoubleLabels31 b m) :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z i) := by
  let p (i : Fin (b+1)) (z : CF31A5PositiveAmbient31 F) :=
    aerial z.1 (cf31A5JointAirIndex31 F ha hAll i)
  let a := cfRealNearCenter31 F h y
  have hp (i : Fin (b+1)) : ContDiff ℝ k (p i) :=
    (cf31A5JointAerial_contDiff31 (cf31A5JointAirIndex31 F ha hAll i)).comp contDiff_fst
  have hr : ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F => z.2) := contDiff_snd
  rcases i with i | (i | i)
  · change ContDiff ℝ k (fun z => (a + z.2*(p i z).1,z.2*(p i z).2))
    exact (contDiff_const.add (hr.mul (hp i).fst)).prodMk (hr.mul (hp i).snd)
  · change ContDiff ℝ k (fun z => (a + z.2*(p i z).1,-(z.2*(p i z).2)))
    exact (contDiff_const.add (hr.mul (hp i).fst)).prodMk ((hr.mul (hp i).snd).neg)
  · by_cases hi : i ∈ F.grounds
    · simp only [cf31A5AllAerialAmbientRawDoubled31,dif_pos hi]
      have hq : ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F =>
          z.1 (.inr (cf31A5JointGroundIndex31 F i hi))) :=
        (contDiff_apply ℝ ℝ (.inr (cf31A5JointGroundIndex31 F i hi) :
          Slot (F.aerials.card-1) F.grounds.card)).comp contDiff_fst
      exact (contDiff_const.add (hr.mul hq)).prodMk contDiff_const
    · simp only [cf31A5AllAerialAmbientRawDoubled31,dif_neg hi]
      exact contDiff_const

private theorem cf31A5AllAerialAmbientRaw_innerAir31 (hAll : F.aerials = Finset.univ)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (i : Fin (b+1))
    (hi : i ∈ F.aerials) :
    cfRealFactorPoint31 (cfRealNearInner31 F h)
        (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x)
        (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨i,hi⟩)) =
      aerial x.val (cf31A5JointAirIndex31 F ha hAll i) := by
  have r := cf31A5PositiveFactorChart_point31 (cfRealNearInner31 F h) ha x
    (.inl (cf31A5JointAirIndex31 F ha hAll i))
  change cfRealFactorPoint31 (cfRealNearInner31 F h)
      (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x)
      (.inl (Fin.cast (Nat.sub_add_cancel ha) (cf31A5JointAirIndex31 F ha hAll i))) =
        aerial x.val (cf31A5JointAirIndex31 F ha hAll i) at r
  have e : Fin.cast (Nat.sub_add_cancel ha) (cf31A5JointAirIndex31 F ha hAll i) =
      (cfActualRealFaceLabels31 F).ia.symm ⟨i,hi⟩ := by
    apply Fin.ext
    rfl
  rw [e] at r
  exact r

theorem cf31A5AllAerialAmbientRawDoubled_actual31 (hAll : F.aerials = Finset.univ)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (r : ℝ)
    (i : CFDoubleLabels31 b m) :
    cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll (x.val,r) i =
      cf31A5AllAerialRawDoubledCollar31 F h
        (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x) y r i := by
  let T := cfRealNearInner31 F h
  let X := cf31A5PositiveFactorChart31 T ha x
  have air (i : Fin (b+1)) (hi : i ∈ F.aerials) :
      cfAffinePoint31 (cfRealNearCenter31 F h y) r
          (aerial x.val (cf31A5JointAirIndex31 F ha hAll i)) =
        cfRealNearParentPoint31 F h X y r (.inl i) :=
    (congrArg (cfAffinePoint31 (cfRealNearCenter31 F h y) r)
      (cf31A5AllAerialAmbientRaw_innerAir31 F h ha hAll x i hi)).symm.trans
      (cfRealNearParentAir_inner31 F h X y r i hi).symm
  rcases i with i | (i | i)
  · exact air i (hAll.symm ▸ Finset.mem_univ i)
  · exact congrArg bar (air i (hAll.symm ▸ Finset.mem_univ i))
  · by_cases hi : i ∈ F.grounds
    · simp only [cf31A5AllAerialAmbientRawDoubled31,dif_pos hi,cf31A5AllAerialRawDoubledCollar31]
      rw [cfRealNearParentGround_inner31 F h _ y r i hi]
      have e := cf31A5PositiveFactorChart_point31 T ha x (.inr (cf31A5JointGroundIndex31 F i hi))
      change cfRealFactorPoint31 T X (.inr (cf31A5JointGroundIndex31 F i hi)) =
        (x.val (.inr (cf31A5JointGroundIndex31 F i hi)),0) at e
      have ef := congrArg (fun p : ℝ × ℝ => p.1) e
      change (cfRealFactorPoint31 T X (.inr (cf31A5JointGroundIndex31 F i hi))).1 =
        x.val (.inr (cf31A5JointGroundIndex31 F i hi)) at ef
      rw [show (cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩ = cf31A5JointGroundIndex31 F i hi from rfl,ef]
    · simp only [cf31A5AllAerialAmbientRawDoubled31,dif_neg hi,cf31A5AllAerialRawDoubledCollar31]
      rw [cfRealNearParentGround_outer31 F h _ y r i hi]

#print axioms cf31A5AllAerialAmbientRawDoubled_contDiff31
#print axioms cf31A5AllAerialAmbientRawDoubled_actual31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
