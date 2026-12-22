import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairChart31
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit inverse collar on the same compact carrier. The inward
parameter is exactly the original ordered ground gap D, and the two
transverse readings are the native whole ellipse coordinates divided
by its positive remaining radius. This is a topological chart on the
same labelled closure, not a completed smooth-corner atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

abbrev CF31COneTwoGroundPairCollarParameter31 := ℝ × (ℝ × ℝ)

def cf31COneTwoGroundPairCollarTarget31 : Set CF31COneTwoGroundPairCollarParameter31 :=
  {z | 0 ≤ z.1 ∧ z.1 < 1/3 ∧ 0 ≤ z.2.2 ∧ z.2.1^2+2*z.2.2^2=1}

private theorem cf31COneTwoGroundPairCollarRadius_pos31 (d : ℝ) (hd : 0 ≤ d) (hs : d < 1/3) :
    0 < cf31COneTwoGroundPairCollarRadius31 d := by
  have hB : d^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hd hs.le 2
  exact Real.sqrt_pos.mpr (by linarith only [hB])

private theorem cf31COneTwoGroundPairCollarRadius_sq31 (d : ℝ) (hd : 0 ≤ d) (hs : d < 1/3) :
    (cf31COneTwoGroundPairCollarRadius31 d)^2=1-d^2/2 := by
  have hB : d^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hd hs.le 2
  exact Real.sq_sqrt (by linarith only [hB])

private theorem cf31COneTwoGroundPairCollarRadius_continuous31 :
    Continuous cf31COneTwoGroundPairCollarRadius31 := by
  unfold cf31COneTwoGroundPairCollarRadius31
  exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.pow 2).div_const 2))

def cf31COneTwoGroundPairCollarFromParent31 (p : CF31COneTwoGroundPairParentScalar31) :
    CF31COneTwoGroundPairCollarParameter31 :=
  (p.2.2,(p.1/cf31COneTwoGroundPairCollarRadius31 p.2.2,
    p.2.1/cf31COneTwoGroundPairCollarRadius31 p.2.2))

private theorem cf31COneTwoGroundPairCollarFromParent_mem31
    (p : cf31COneTwoGroundPairChartTarget31) :
    cf31COneTwoGroundPairCollarFromParent31 p.val ∈ cf31COneTwoGroundPairCollarTarget31 := by
  let X := p.val.1
  let H := p.val.2.1
  let D := p.val.2.2
  let q := cf31COneTwoGroundPairCollarRadius31 D
  obtain ⟨hH,hD,hs,hM⟩ := p.property
  have hq : 0 < q := cf31COneTwoGroundPairCollarRadius_pos31 D hD hs
  have hq2 : q^2=1-D^2/2 := cf31COneTwoGroundPairCollarRadius_sq31 D hD hs
  refine ⟨hD,hs,div_nonneg hH hq.le,?_⟩
  change (X/q)^2+2*(H/q)^2=1
  have he : X^2+2*H^2=q^2 := by
    rw [hq2]
    linarith only [hM]
  calc
    _ = (X^2+2*H^2)/q^2 := by ring
    _ = _ := by rw [he,div_self (pow_ne_zero 2 hq.ne')]

private theorem cf31COneTwoGroundPairCollarToParent_mem31
    (z : cf31COneTwoGroundPairCollarTarget31) :
    cf31COneTwoGroundPairCollarValue31 z.val.1 z.val.2.1 z.val.2.2 ∈
      cf31COneTwoGroundPairChartTarget31 := by
  let d := z.val.1
  let u := z.val.2.1
  let v := z.val.2.2
  let q := cf31COneTwoGroundPairCollarRadius31 d
  obtain ⟨hd,hs,hv,hM⟩ := z.property
  have hq : 0 < q := cf31COneTwoGroundPairCollarRadius_pos31 d hd hs
  have hq2 : q^2=1-d^2/2 := cf31COneTwoGroundPairCollarRadius_sq31 d hd hs
  refine ⟨mul_nonneg hq.le hv,hd,hs,?_⟩
  change (q*u)^2+2*(q*v)^2+d^2/2=1
  calc
    _ = q^2*(u^2+2*v^2)+d^2/2 := by ring
    _ = _ := by
      rw [show u^2+2*v^2=1 from hM,mul_one,hq2]
      ring

def cf31COneTwoGroundPairScalarCollarHomeomorph31 :
    (cf31COneTwoGroundPairChartTarget31) ≃ₜ (cf31COneTwoGroundPairCollarTarget31) where
  toFun p := ⟨cf31COneTwoGroundPairCollarFromParent31 p.val,
    cf31COneTwoGroundPairCollarFromParent_mem31 p⟩
  invFun z := ⟨cf31COneTwoGroundPairCollarValue31 z.val.1 z.val.2.1 z.val.2.2,
    cf31COneTwoGroundPairCollarToParent_mem31 z⟩
  left_inv p := by
    apply Subtype.ext
    let q := cf31COneTwoGroundPairCollarRadius31 p.val.2.2
    have hq : 0 < q := cf31COneTwoGroundPairCollarRadius_pos31 p.val.2.2 p.property.2.1 p.property.2.2.1
    change (q*(p.val.1/q),q*(p.val.2.1/q),p.val.2.2)=p.val
    apply Prod.ext
    · change q*(p.val.1/q)=p.val.1
      exact (mul_comm q _).trans (div_mul_cancel₀ _ hq.ne')
    · apply Prod.ext
      · change q*(p.val.2.1/q)=p.val.2.1
        exact (mul_comm q _).trans (div_mul_cancel₀ _ hq.ne')
      · rfl
  right_inv z := by
    apply Subtype.ext
    let q := cf31COneTwoGroundPairCollarRadius31 z.val.1
    have hq : 0 < q := cf31COneTwoGroundPairCollarRadius_pos31 z.val.1 z.property.1 z.property.2.1
    change (z.val.1,(q*z.val.2.1/q,q*z.val.2.2/q))=z.val
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change q*z.val.2.1/q=z.val.2.1
        rw [mul_comm q]
        exact mul_div_cancel_right₀ _ hq.ne'
      · change q*z.val.2.2/q=z.val.2.2
        rw [mul_comm q]
        exact mul_div_cancel_right₀ _ hq.ne'
  continuous_toFun := by
    let C := cf31COneTwoGroundPairChartTarget31
    have hX : Continuous (fun p : C => p.val.1) := continuous_fst.comp continuous_subtype_val
    have hH : Continuous (fun p : C => p.val.2.1) := continuous_snd.fst.comp continuous_subtype_val
    have hD : Continuous (fun p : C => p.val.2.2) := continuous_snd.snd.comp continuous_subtype_val
    have hq : Continuous (fun p : C => cf31COneTwoGroundPairCollarRadius31 p.val.2.2) :=
      cf31COneTwoGroundPairCollarRadius_continuous31.comp hD
    have hn (p : C) : cf31COneTwoGroundPairCollarRadius31 p.val.2.2 ≠ 0 :=
      (cf31COneTwoGroundPairCollarRadius_pos31 p.val.2.2 p.property.2.1 p.property.2.2.1).ne'
    exact (hD.prodMk ((hX.div hq hn).prodMk (hH.div hq hn))).subtype_mk _
  continuous_invFun := by
    let C := cf31COneTwoGroundPairCollarTarget31
    have hD : Continuous (fun z : C => z.val.1) := continuous_fst.comp continuous_subtype_val
    have hu : Continuous (fun z : C => z.val.2.1) := continuous_snd.fst.comp continuous_subtype_val
    have hv : Continuous (fun z : C => z.val.2.2) := continuous_snd.snd.comp continuous_subtype_val
    have hq : Continuous (fun z : C => cf31COneTwoGroundPairCollarRadius31 z.val.1) :=
      cf31COneTwoGroundPairCollarRadius_continuous31.comp hD
    exact ((hq.mul hu).prodMk ((hq.mul hv).prodMk hD)).subtype_mk _

def cf31COneTwoGroundPairCollarHomeomorph31 :
    (cf31COneTwoGroundPairChartSource31) ≃ₜ (cf31COneTwoGroundPairCollarTarget31) :=
  cf31COneTwoGroundPairChartHomeomorph31.trans cf31COneTwoGroundPairScalarCollarHomeomorph31

theorem cf31COneTwoGroundPairCollarHomeomorph_nativeRead31 (z : cf31COneTwoGroundPairCollarTarget31) :
    cf31COneTwoGroundPairParentRead31 (cf31COneTwoGroundPairCollarHomeomorph31.symm z).val =
      cf31COneTwoGroundPairCollarValue31 z.val.1 z.val.2.1 z.val.2.2 :=
  cf31COneTwoGroundPairChartHomeomorph_nativeRead31 (cf31COneTwoGroundPairScalarCollarHomeomorph31.symm z)

theorem cf31COneTwoGroundPairCollarHomeomorph_tripleRead31
    (z : cf31COneTwoGroundPairCollarTarget31) (j : Fin 2) (i : ↥(cf31COneTwoTriple31 j).val) :
    let w := (cf31COneTwoGroundPairCollarHomeomorph31.symm z).val
    (w.val (cf31COneTwoTriple31 j)).val i =
      cf31ARRTWClusterShape31 Finset.univ
        (cf31COneTwoGroundPairTriplePoints31 j
          (cf31COneTwoGroundPairCollarValue31 z.val.1 z.val.2.1 z.val.2.2)) i := by
  intro w
  have hw : cf31COneTwoParentD31 w.val < 1/3 := (cf31COneTwoGroundPairCollarHomeomorph31.symm z).property
  have r := cf31COneTwoGroundPairTriple_nativeRead31 j w (lt_trans hw (by norm_num)) i
  have e : cf31COneTwoGroundPairParentRead31 w =
      cf31COneTwoGroundPairCollarValue31 z.val.1 z.val.2.1 z.val.2.2 :=
    cf31COneTwoGroundPairCollarHomeomorph_nativeRead31 z
  rw [e] at r
  exact r

#print axioms cf31COneTwoGroundPairScalarCollarHomeomorph31
#print axioms cf31COneTwoGroundPairCollarHomeomorph31
#print axioms cf31COneTwoGroundPairCollarHomeomorph_nativeRead31
#print axioms cf31COneTwoGroundPairCollarHomeomorph_tripleRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
