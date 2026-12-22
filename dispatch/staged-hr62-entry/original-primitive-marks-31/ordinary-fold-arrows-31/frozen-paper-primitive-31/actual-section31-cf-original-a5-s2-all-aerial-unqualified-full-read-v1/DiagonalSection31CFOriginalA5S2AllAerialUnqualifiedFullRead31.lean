import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInwardInnerChart31
import HigherReconstruction.DiagonalSection31CFOriginalA5RealTwoGroundWithoutClean31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The exact first-upper and outside-ground reads in the original
full moment-one factor, with no Clean assumption. The signed parameter
is recovered even at zero because the original outside gap is nonzero.
The factor uses its own positive center/radius, not a free gauge. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

private theorem cf31A5AllAerialUnqualifiedFirstIndex_zero31 :
    cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll 0 = 0 := by
  let A := (cfActualRealFaceLabels31 F).ia
  let i : Fin F.aerials.card := Fin.cast (Nat.sub_add_cancel ha) 0
  have h : (A i).val = 0 := cf31A5AllAerialInwardAirLabel_zero31 F ha hAll
  have e : (⟨0,by rw [hAll]; exact Finset.mem_univ _⟩ : ↥F.aerials) = A i :=
    Subtype.ext h.symm
  change Fin.cast (Nat.sub_add_cancel ha).symm
    (A.symm (⟨0,by rw [hAll]; exact Finset.mem_univ _⟩ : ↥F.aerials)) = 0
  rw [e,Equiv.symm_apply_apply]
  exact Fin.ext rfl

theorem cf31A5AllAerialUnqualifiedFull_normalReads31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :
    let S := cf31A5AllAerialFullRetained31 b m
    let w := cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val
    let R := cf31ARRTWClusterRadius31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val)
    0 < R ∧ (w (cf31A5AllAerialFullFirst31 b m)).2 = z.val.2 / R ∧
      (w (cf31A5AllAerialFullOutside31 (b:=b) j.val)).1 -
        (w (cf31A5AllAerialFullFirst31 b m)).1 = ((-1:ℝ)^F.before) / R := by
  intro S w R
  let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val
  let a := cf31ARRTWClusterCenter31 S.val v
  have hm : ¬ ∀ k ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F k := by
    intro hs
    exact j.property (hs (.inr (.inr j.val)) (Finset.mem_univ _))
  have hmpos : 0 < cf31ARRTWClusterMoment31 S.val v :=
    Set.mem_iInter.mp z.property.2 (⟨S,hm⟩ : CF31A5AllAerialMixedRetained31 F)
  have hR : 0 < R := Real.sqrt_pos.mpr hmpos
  let q : ℝ := (cfRealExactGroundMark31 F).val
  have hv : v (.inl 0) = (q,z.val.2) := by
    change cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.val.1 z.val.2 (.inl 0) = (q,z.val.2)
    rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll z.val.1 z.val.2 0,
      cf31A5AllAerialUnqualifiedFirstIndex_zero31 F ha hAll]
    change (q+z.val.2*0,z.val.2*1) = (q,z.val.2)
    rw [mul_zero,add_zero,mul_one]
  have hg : (v (.inr (.inr j.val))).1 - (v (.inl 0)).1 = (-1:ℝ)^F.before := by
    have hO : v (.inr (.inr j.val)) = (((cfRealExactGroundOutside31 F j).val : ℝ),(0:ℝ)) :=
      cf31A5OriginalUnqualifiedRawDoubled_outsideRead31 F ha hAll z.val j
    rw [hO,hv]
    exact cf31A5OriginalTwoGround_signedGap31 F hTwo j
  have ha₂ : a.2 = 0 := by
    let f : Fin (b+1) → ℝ := fun i =>
      (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.val.1 z.val.2 (.inl i)).2
    change (∑ i : CFDoubleLabels31 b m, (v i).2) /
      ((Finset.univ : Finset (CFDoubleLabels31 b m)).card : ℝ) = 0
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change ((∑ i, f i) + ((∑ i, -f i) + ∑ _ : Fin m, (0:ℝ))) /
      ((Finset.univ : Finset (CFDoubleLabels31 b m)).card : ℝ) = 0
    rw [Finset.sum_const_zero,add_zero,Finset.sum_neg_distrib,add_neg_cancel,zero_div]
  have hw (i : ↥S.val) : w i = cf31ARRTWClusterShape31 S.val v i.val := by
    have hS : ¬ ∀ k ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F k := hm
    change (if p : ∀ k ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F k then
        cf31ARRTWClusterShape31 (Finset.univ : Finset ↥S.val)
          (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S p z.val.1) i
      else cf31ARRTWClusterShape31 S.val v i.val) = cf31ARRTWClusterShape31 S.val v i.val
    exact dif_neg hS
  refine ⟨hR,?_,?_⟩
  · rw [hw]
    change R⁻¹*((v (.inl 0)).2-a.2) = z.val.2 / R
    rw [ha₂,sub_zero,hv]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  · rw [hw,hw]
    change R⁻¹*((v (.inr (.inr j.val))).1-a.1) - R⁻¹*((v (.inl 0)).1-a.1) =
      ((-1:ℝ)^F.before) / R
    calc
      _ = R⁻¹*((v (.inr (.inr j.val))).1-(v (.inl 0)).1) := by ring
      _ = ((-1:ℝ)^F.before) / R := by
        rw [hg]
        exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

theorem cf31A5AllAerialUnqualifiedFull_normalRecover31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :
    let S := cf31A5AllAerialFullRetained31 b m
    let w := cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val
    let d := (w (cf31A5AllAerialFullOutside31 (b:=b) j.val)).1 -
      (w (cf31A5AllAerialFullFirst31 b m)).1
    d ≠ 0 ∧ (-1:ℝ)^F.before * ((w (cf31A5AllAerialFullFirst31 b m)).2 / d) = z.val.2 := by
  intro S w d
  let R := cf31ARRTWClusterRadius31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val)
  obtain ⟨hR,hheight,hgap⟩ := cf31A5AllAerialUnqualifiedFull_normalReads31 F ha hAll hTwo j z
  change 0 < R at hR
  change (w (cf31A5AllAerialFullFirst31 b m)).2 = z.val.2 / R at hheight
  have E : ((-1:ℝ)^F.before) ≠ 0 := pow_ne_zero _ (by norm_num)
  change d = ((-1:ℝ)^F.before)/R at hgap
  have hn : d ≠ 0 := fun e => (div_ne_zero E hR.ne') (hgap.symm.trans e)
  refine ⟨hn,?_⟩
  rw [hheight,hgap]
  field_simp [E,hR.ne']

#print axioms cf31A5AllAerialUnqualifiedFull_normalReads31
#print axioms cf31A5AllAerialUnqualifiedFull_normalRecover31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
