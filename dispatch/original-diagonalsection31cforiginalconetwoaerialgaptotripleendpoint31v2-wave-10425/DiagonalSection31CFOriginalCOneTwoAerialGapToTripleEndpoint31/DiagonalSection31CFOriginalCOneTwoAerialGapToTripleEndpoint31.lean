import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoEndpointAngle31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapChartInverse31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleAngleChart31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The genuinely needed reverse angle transition is from an aerial
gap to the invariant-triple chart. On that overlap δ=p−q_j has fixed
nonzero horizontal sign; this includes both zero-height sine
endpoints. The same original carrier and child angular coordinate
are used in the differentiable extension. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoAerialGapToTripleRadius31 (j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((2/3:ℝ)*(p.1-(j.val:ℝ))^2+2*p.2^2)/cf31COneTwoAerialGapQ31 p

def cf31COneTwoAerialGapToTripleEndpoint31 (j : Fin 2) (right : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cf31COneTwoAerialGapToTripleRadius31 j p,
    cf31COneTwoEndpointAngle31 right (p.1-(j.val:ℝ)) p.2)

theorem cf31COneTwoAerialGapToTripleEndpoint_contDiffAt31 (j : Fin 2) (right : Bool) (p : ℝ × ℝ)
    (hδ : p.1 ≠ (j.val:ℝ)) :
    ContDiffAt ℝ ⊤ (cf31COneTwoAerialGapToTripleEndpoint31 j right) p := by
  let f (z : ℝ × ℝ) := z.1-(j.val:ℝ)
  let N (z : ℝ × ℝ) := (2/3:ℝ)*(f z)^2+2*z.2^2
  let Q (z : ℝ × ℝ) := (z.1-1/2)^2+2*z.2^2+1/2
  let O : Set (ℝ × ℝ) := {z | 0 < N z}
  have hf : ContDiff ℝ ⊤ f := contDiff_fst.sub contDiff_const
  have hN : ContDiff ℝ ⊤ N :=
    (contDiff_const.mul (hf.pow 2)).add (contDiff_const.mul (contDiff_snd.pow 2))
  have hQ : ContDiff ℝ ⊤ Q :=
    (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).add
      contDiff_const
  have hNp : 0 < N p := add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hδ)))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have hQp : 0 < Q p := by
    change 0 < (p.1-1/2)^2+2*p.2^2+1/2
    nlinarith only [sq_nonneg (p.1-(1/2:ℝ)),sq_nonneg p.2]
  have o : IsOpen O := isOpen_lt continuous_const hN.continuous
  have hn : ContDiffAt ℝ ⊤ (fun z => Real.sqrt (N z)) p :=
    (hN.contDiffOn.sqrt (fun z hz => (show 0 < N z from hz).ne')).contDiffAt (o.mem_nhds hNp)
  let VO : Set (ℝ × ℝ) := {z | 0 < Q z}
  have oq : IsOpen VO := isOpen_lt continuous_const hQ.continuous
  have hq : ContDiffAt ℝ ⊤ (fun z => Real.sqrt (Q z)) p :=
    (hQ.contDiffOn.sqrt (fun z hz => (show 0 < Q z from hz).ne')).contDiffAt (oq.mem_nhds hQp)
  have hr : ContDiffAt ℝ ⊤ (cf31COneTwoAerialGapToTripleRadius31 j) p :=
    hn.div hq (Real.sqrt_pos.mpr hQp).ne'
  have ht : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => cf31COneTwoEndpointAngle31 right (f z) z.2) p :=
    by
      let v (z : ℝ × ℝ) := (f z,z.2)
      let t (z : ℝ × ℝ) := cf31COneTwoEndpointAngle31 right z.1 z.2
      change ContDiffAt ℝ ⊤ (t ∘ v) p
      have ht : ContDiffAt ℝ ⊤ t (v p) :=
        cf31COneTwoEndpointAngle_contDiffAt31 right (f p,p.2) (sub_ne_zero.mpr hδ)
      have hv : ContDiffAt ℝ ⊤ v p := (hf.prodMk contDiff_snd).contDiffAt
      exact ht.comp p hv
  exact hr.prodMk ht

theorem cf31COneTwoAerialGapToTripleEndpoint_nativeRead31 (i : Fin 3) (j : Fin 2) (right : Bool)
    (p : cf31COneTwoAerialGapTarget31 i)
    (hside : if right then p.val.1 < (j.val:ℝ) else (j.val:ℝ) < p.val.1)
    (ht : ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val ∈
      cf31COneTwoTripleChartSource31 j) :
    let w := ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val
    (cf31COneTwoOriginalAngleChart31 j ⟨w,ht⟩).val =
      cf31COneTwoAerialGapToTripleEndpoint31 j right p.val := by
  intro w
  let z := cf31COneTwoOriginalAngleChart31 j ⟨w,ht⟩
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  let q := cf31COneTwoAerialGapQ31 p.val
  let d := p.val.1-(j.val:ℝ)
  let b := p.val.2
  let r := cf31COneTwoActualTripleScale31 j w.val
  let u := cf31COneTwoTripleDirection31 j w.val
  have qpos : 0 < q := cf31COneTwoAerialGapQ_pos31 p.val
  have h := cf31COneTwoAerialGapChartEquiv_nativeRead31 i p
  have he : cf31COneTwoGroundPairParentRead31 w = cf31COneTwoAerialGapParent31 p.val := h
  have eX : X = (p.val.1-1/2)/q := congrArg (fun y : CF31COneTwoGroundPairParentScalar31 => y.1) he
  have eH : H = b/q := congrArg (fun y : CF31COneTwoGroundPairParentScalar31 => y.2.1) he
  have eD : D = 1/q := congrArg (fun y : CF31COneTwoGroundPairParentScalar31 => y.2.2) he
  have eδ : cf31COneTwoParentDelta31 j X D = d/q := by
    rw [eX,eD]
    unfold cf31COneTwoParentDelta31 cf31COneTwoGroundSide31 d
    field_simp [qpos.ne'] <;> ring
  obtain ⟨hrX,hrH,hr⟩ := cf31COneTwoActualTripleScale_read31 j w.val w.property
  change cf31COneTwoParentDelta31 j X D = r*u.1 at hrX
  change H = r*u.2 at hrH
  change r = cf31COneTwoTripleRadius31 (cf31COneTwoParentDelta31 j X D) H at hr
  rw [eδ] at hrX hr
  rw [eH] at hrH hr
  have dn : d ≠ 0 := sub_ne_zero.mpr (cf31COneTwoAerialGapInterval_noncollision31 p.property.1 j)
  have rd : 0 < r := by
    rw [hr]
    change 0 < Real.sqrt ((2/3:ℝ)*(d/q)^2+2*(b/q)^2)
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num) (sq_pos_of_ne_zero (div_ne_zero dn qpos.ne')))
      (mul_nonneg (by norm_num) (sq_nonneg _)))
  have eScale : r = cf31COneTwoAerialGapToTripleRadius31 j p.val := by
    rw [hr]
    change Real.sqrt ((2/3:ℝ)*(d/q)^2+2*(b/q)^2) =
      Real.sqrt ((2/3:ℝ)*d^2+2*b^2)/q
    have e : (2/3:ℝ)*(d/q)^2+2*(b/q)^2 = ((2/3:ℝ)*d^2+2*b^2)/q^2 := by ring
    have he : 0 ≤ (2/3:ℝ)*d^2+2*b^2 :=
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg d)) (mul_nonneg (by norm_num) (sq_nonneg b))
    rw [e,Real.sqrt_div he,Real.sqrt_sq qpos.le]
  have anglePr := cf31COneTwoOriginalAngleChart_ambientRead31 j z
  have angleW : (cf31COneTwoOriginalAngleChart31 j).symm z =
      (⟨w,ht⟩ : cf31COneTwoTripleChartSource31 j) :=
    (cf31COneTwoOriginalAngleChart31 j).symm_apply_apply _
  rw [angleW] at anglePr
  have eR : r = z.val.1 := congrArg (fun t : CF31COneTwoCollarScalar31 => t.2.2.2.2) anglePr
  have eUV : u = cf31COneTwoAngleEllipse31 z.val.2 :=
    congrArg (fun t : CF31COneTwoCollarScalar31 => t.2.2.2.1) anglePr
  have hu : u ∈ cf31COneTwoClosedHalfEllipse31 := by
    rw [eUV]
    exact cf31COneTwoAngleEllipse_mem31 z.val.2 z.property.1.2
  have eangle : cf31COneTwoEllipseAngle31 u = z.val.2 := by
    rw [eUV]
    exact cf31COneTwoEllipseAngle_left31 z.val.2 z.property.1.2
  have ed : d = (q*r)*u.1 := by
    exact ((div_eq_iff qpos.ne').mp hrX).trans (by ring)
  have eb : b = (q*r)*u.2 := by
    exact ((div_eq_iff qpos.ne').mp hrH).trans (by ring)
  have hqr : 0 < q*r := mul_pos qpos rd
  have earg : b/d=u.2/u.1 := by
    have hn : u.1 ≠ 0 := by
      intro e
      exact dn (ed.trans (by rw [e,mul_zero]))
    calc
      b/d = ((q*r)*u.2)/((q*r)*u.1) :=
        congrArg₂ (fun x y : ℝ => x/y) eb ed
      _ = u.2/u.1 := by field_simp [hqr.ne',hn] <;> ring
  have hs : if right then u.1<0 else 0<u.1 := by
    cases right
    · change 0 < u.1
      change (j.val:ℝ) < p.val.1 at hside
      have hp : 0 < d := sub_pos.mpr hside
      rw [ed] at hp
      by_contra! hq
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hqr.le hq)) hp
    · change u.1 < 0
      change p.val.1 < (j.val:ℝ) at hside
      have hp : d<0 := sub_neg.mpr hside
      rw [ed] at hp
      by_contra! hq
      exact (not_lt_of_ge (mul_nonneg hqr.le hq)) hp
  have ea := (cf31COneTwoEndpointAngle_ellipseRead31 right u hu hs).trans eangle
  apply Prod.ext
  · exact eR.symm.trans eScale
  · change z.val.2 = cf31COneTwoEndpointAngle31 right d b
    refine ea.symm.trans ?_
    unfold cf31COneTwoEndpointAngle31
    rw [earg]

#print axioms cf31COneTwoAerialGapToTripleEndpoint_contDiffAt31
#print axioms cf31COneTwoAerialGapToTripleEndpoint_nativeRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
