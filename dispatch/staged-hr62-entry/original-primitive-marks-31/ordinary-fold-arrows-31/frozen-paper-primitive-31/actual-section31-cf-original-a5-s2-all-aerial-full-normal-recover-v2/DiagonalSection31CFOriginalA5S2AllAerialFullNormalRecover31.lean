import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointRetainedCoordinates31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Normal-coordinate inverse read on the full original doubled
ellipsoid of the same all-aerial S₂ collar. The first upper point and
the original outside ground remain separated even at zero scale.
Their normalized real gap and the first upper height recover the
original scale, not a ratio between unrelated retained subsets. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5JointAirIndex31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31
open private cf31A5ZeroAirFactorGround31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundOuter31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialFullRetained31 (b m : ℕ) : CF31ARRTWRetainedSubset31 b m := by
  refine ⟨Finset.univ,?_⟩
  apply Finset.one_lt_card.mpr
  refine ⟨.inl 0,Finset.mem_univ _,.inr (.inl 0),Finset.mem_univ _,?_⟩
  intro e
  cases e

abbrev cf31A5AllAerialFullFirst31 (b m : ℕ) : ↥(cf31A5AllAerialFullRetained31 b m).val :=
  ⟨.inl 0,Finset.mem_univ _⟩

abbrev cf31A5AllAerialFullOutside31 (j : Fin m) : ↥(cf31A5AllAerialFullRetained31 b m).val :=
  ⟨.inr (.inr j),Finset.mem_univ _⟩

private theorem cf31A5AllAerialAmbientFirstIndex_zero31 :
    cf31A5JointAirIndex31 F ha hAll 0 = 0 := by
  let E : Fin F.aerials.card ≃o ↥F.aerials := F.aerials.orderIsoOfFin rfl
  let i₀ : Fin F.aerials.card := ⟨0,ha⟩
  let p₀ : ↥F.aerials := ⟨0,hAll.symm ▸ Finset.mem_univ _⟩
  have hmin : p₀ ≤ E i₀ := by
    change (0 : Fin (b+1)) ≤ (E i₀).val
    exact Fin.zero_le _
  have hi := E.symm.monotone hmin
  rw [E.symm_apply_apply] at hi
  apply Fin.ext
  change (E.symm p₀).val = 0
  exact Nat.eq_zero_of_le_zero hi

theorem cf31A5AllAerialAmbientRawDoubled_first31 (z : CF31A5PositiveAmbient31 F) :
    cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inl 0) =
      (cfRealNearCenter31 F h y,z.2) := by
  simp only [cf31A5AllAerialAmbientRawDoubled31,cf31A5AllAerialAmbientFirstIndex_zero31 F ha hAll]
  change (cfRealNearCenter31 F h y+z.2*0,z.2*1) = (cfRealNearCenter31 F h y,z.2)
  rw [mul_zero,add_zero,mul_one]

theorem cf31A5AllAerialAmbientRawDoubled_outsideGap31
    (j : {j : Fin m // j ∉ F.grounds}) (z : CF31A5PositiveAmbient31 F) :
    (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inr (.inr j.val))).1 -
      (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inl 0)).1 =
      (-1:ℝ)^F.before := by
  let B := cfRealNearOuter31 F h
  have a0 : b+1-F.aerials.card = 0 := by
    rw [hAll,Finset.card_univ,Fintype.card_fin,Nat.sub_self]
  let p := cfRealExactGroundMark31 F
  let l := cfRealExactGroundOutside31 F j
  have hTwo : m-F.grounds.card+1 = 2 := (cf31A5ZeroAirFactorGround31 B y a0 p).1
  have hp : cfRealNearCenter31 F h y = (F.before : ℝ) := by
    change (cfRealFactorPoint31 B y (.inr p)).1 = _
    rw [(cf31A5ZeroAirFactorGround31 B y a0 p).2,cfRealExactGroundMark_rank31]
  have hbr : F.before < 2 := by
    rw [← cfRealExactGroundMark_rank31 F]
    exact lt_of_lt_of_le p.isLt hTwo.le
  have hl : l.val < 2 := lt_of_lt_of_le l.isLt hTwo.le
  have hn : l.val ≠ F.before := (cfRealExactGroundOutside_rank31 F j).1
  rw [cf31A5AllAerialAmbientRawDoubled_first31 F h ha y hAll z]
  simp only [cf31A5AllAerialAmbientRawDoubled31,dif_neg j.property]
  change (cfRealFactorPoint31 B y (.inr l)).1 - cfRealNearCenter31 F h y = _
  rw [(cf31A5ZeroAirFactorGround31 B y a0 l).2,hp]
  have e : F.before = 0 ∨ F.before = 1 := by omega
  rcases e with e | e
  · have f : l.val = 1 := by omega
    simp [e,f]
  · have f : l.val = 0 := by omega
    simp [e,f]

private theorem cf31A5AllAerialFullRetained_mixed31
    (j : {j : Fin m // j ∉ F.grounds}) :
    ¬ ∀ i ∈ (cf31A5AllAerialFullRetained31 b m).val,
      cf31A5AllAerialCollarClusterLabel31 F i := by
  intro hs
  exact j.property (hs (.inr (.inr j.val)) (Finset.mem_univ _))

theorem cf31A5AllAerialFullJoint_normalReads31
    (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    let S := cf31A5AllAerialFullRetained31 b m
    let w := cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val
    let R := cf31ARRTWClusterRadius31 S.val (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val)
    0 < R ∧ (w (cf31A5AllAerialFullFirst31 b m)).2 = z.val.2 / R ∧
      (w (cf31A5AllAerialFullOutside31 (b:=b) j.val)).1 -
        (w (cf31A5AllAerialFullFirst31 b m)).1 = ((-1:ℝ)^F.before) / R := by
  intro S w R
  let v := cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val
  let a := cf31ARRTWClusterCenter31 S.val v
  have hm := cf31A5AllAerialFullRetained_mixed31 F j
  have hR : 0 < R :=
    (cf31A5AllAerialMixedCommonOpen_radius31 (k:=1) F h ha y hAll
      (⟨S,hm⟩ : CF31A5AllAerialMixedRetained31 F)).1 z.val z.property
  have hv : v (.inl 0) = (cfRealNearCenter31 F h y,z.val.2) :=
    cf31A5AllAerialAmbientRawDoubled_first31 F h ha y hAll z.val
  have hg : (v (.inr (.inr j.val))).1 - (v (.inl 0)).1 = (-1:ℝ)^F.before :=
    cf31A5AllAerialAmbientRawDoubled_outsideGap31 F h ha y hAll j z.val
  have ha₂ : a.2 = 0 := by
    let f : Fin (b+1) → ℝ := fun i =>
      (cfAffinePoint31 (cfRealNearCenter31 F h y) z.val.2
        (aerial z.val.1 (cf31A5JointAirIndex31 F ha hAll i))).2
    have hg0 (i : Fin m) : (v (.inr (.inr i))).2 = 0 := by
      by_cases hi : i ∈ F.grounds
      · simp only [v,cf31A5AllAerialAmbientRawDoubled31,dif_pos hi]
      · simp only [v,cf31A5AllAerialAmbientRawDoubled31,dif_neg hi]
    change (∑ i : CFDoubleLabels31 b m, (v i).2) /
      ((Finset.univ : Finset (CFDoubleLabels31 b m)).card : ℝ) = 0
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change ((∑ i, f i) + ((∑ i, -f i) + ∑ i : Fin m, (v (.inr (.inr i))).2)) /
      ((Finset.univ : Finset (CFDoubleLabels31 b m)).card : ℝ) = 0
    simp only [hg0,Finset.sum_const_zero,add_zero,Finset.sum_neg_distrib,add_neg_cancel,zero_div]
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

theorem cf31A5AllAerialFullJoint_normalRecover31
    (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    let S := cf31A5AllAerialFullRetained31 b m
    let w := cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z.val
    let d := (w (cf31A5AllAerialFullOutside31 (b:=b) j.val)).1 -
      (w (cf31A5AllAerialFullFirst31 b m)).1
    d ≠ 0 ∧ (-1:ℝ)^F.before * ((w (cf31A5AllAerialFullFirst31 b m)).2 / d) = z.val.2 := by
  intro S w d
  let R := cf31ARRTWClusterRadius31 S.val (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val)
  obtain ⟨hR,hheight,hgap⟩ := cf31A5AllAerialFullJoint_normalReads31 F h ha y hAll j z
  change 0 < R at hR
  change (w (cf31A5AllAerialFullFirst31 b m)).2 = z.val.2 / R at hheight
  have E : ((-1:ℝ)^F.before) ≠ 0 := pow_ne_zero _ (by norm_num)
  change d = ((-1:ℝ)^F.before)/R at hgap
  have hn : d ≠ 0 := fun e => (div_ne_zero E hR.ne') (hgap.symm.trans e)
  refine ⟨hn,?_⟩
  rw [hheight,hgap]
  field_simp [E,hR.ne']

#print axioms cf31A5AllAerialAmbientRawDoubled_first31
#print axioms cf31A5AllAerialAmbientRawDoubled_outsideGap31
#print axioms cf31A5AllAerialFullJoint_normalReads31
#print axioms cf31A5AllAerialFullJoint_normalRecover31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
