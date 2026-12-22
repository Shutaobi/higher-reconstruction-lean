import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairCollar31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoChiGauge31
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The outward sign on the original ground-pair facet D=0. The
angular coordinate below is the actual weak whole-moment-one section
of the checked ARRTW collar. The derivative is that of the ordered
printed first-aerial coordinates, extended across D=0 at positive
height. No oriented manifold integration is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundCollarV31 (θ : ℝ) : ℝ :=
  Real.sqrt (1/2:ℝ)*Real.sin θ

def cf31COneTwoGroundCollarChi31 (θ : ℝ) : ℝ :=
  -Real.cos θ / cf31COneTwoGroundCollarV31 θ

def cf31COneTwoGroundCollarRate31 (θ : ℝ) : ℝ :=
  Real.sqrt (1/2:ℝ) / (cf31COneTwoGroundCollarV31 θ)^2

theorem cf31COneTwoGroundCollarV_pos31 (θ : ℝ) (h₀ : 0 < θ) (hπ : θ < Real.pi) :
    0 < cf31COneTwoGroundCollarV31 θ :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sin_pos_of_pos_of_lt_pi h₀ hπ)

def cf31COneTwoGroundCollarAngleParameter31 (d θ : ℝ) (h₀ : 0 ≤ d) (hD : d < 1/3)
    (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) : cf31COneTwoGroundPairCollarTarget31 := by
  have hV : 0 ≤ cf31COneTwoGroundCollarV31 θ :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hM : (Real.cos θ)^2+2*(cf31COneTwoGroundCollarV31 θ)^2=1 := by
    unfold cf31COneTwoGroundCollarV31
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    calc
      _ = (Real.sin θ)^2+(Real.cos θ)^2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ
  exact ⟨(d,(Real.cos θ,cf31COneTwoGroundCollarV31 θ)),h₀,hD,hV,hM⟩

def cf31COneTwoGroundCollarAnglePoint31 (d θ : ℝ) (h₀ : 0 ≤ d) (hD : d < 1/3)
    (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) : cf31ARRTWOpenEllipsoidClosure31 0 2 :=
  (cf31COneTwoGroundPairCollarHomeomorph31.symm
    (cf31COneTwoGroundCollarAngleParameter31 d θ h₀ hD hθ)).val

theorem cf31COneTwoGroundCollarAnglePoint_read31 (d θ : ℝ) (h₀ : 0 ≤ d) (hD : d < 1/3)
    (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) :
    cf31COneTwoGroundPairParentRead31 (cf31COneTwoGroundCollarAnglePoint31 d θ h₀ hD hθ) =
      cf31COneTwoGroundPairCollarValue31 d (Real.cos θ) (cf31COneTwoGroundCollarV31 θ) :=
  cf31COneTwoGroundPairCollarHomeomorph_nativeRead31
    (cf31COneTwoGroundCollarAngleParameter31 d θ h₀ hD hθ)

def cf31COneTwoGroundCollarGapRatio31 (d : ℝ) : ℝ :=
  d / cf31COneTwoGroundPairCollarRadius31 d

def cf31COneTwoGroundCollarToPrinted31 (p : ℝ × ℝ) : ℝ × ℝ :=
  let χ := cf31COneTwoGroundCollarChi31 p.2
  let ρ := cf31COneTwoGroundCollarGapRatio31 p.1 * (cf31COneTwoGroundCollarV31 p.2)⁻¹
  (χ-(1/2:ℝ)*ρ,χ+(1/2:ℝ)*ρ)

private theorem cf31COneTwoGroundCollarRadius_posOn31 (d : ℝ) (h₀ : 0 ≤ d)
    (hD : d < 1/3) : 0 < cf31COneTwoGroundPairCollarRadius31 d := by
  have hb : d^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ h₀ hD.le 2
  exact Real.sqrt_pos.mpr (by linarith only [hb])

/-- Strict interior: both slots are read on the same native collar,
normalizing its own positive parent, not another configuration. -/
theorem cf31COneTwoGroundCollarToPrinted_native31 (d θ : ℝ) (hd : 0 < d) (hD : d < 1/3)
    (h₀ : 0 < θ) (hπ : θ < Real.pi) :
    let w := cf31COneTwoGroundCollarAnglePoint31 d θ hd.le hD ⟨h₀.le,hπ.le⟩
    ∃ hH : 0 < cf31COneTwoParentH31 w.val, ∃ hD' : 0 < cf31COneTwoParentD31 w.val,
      let x := cfNormalizeAffine31 (cf31COneTwoParentPositiveConfig31
        (cf31COneTwoParentX31 w.val) (cf31COneTwoParentH31 w.val)
        (cf31COneTwoParentD31 w.val) hH hD')
      (x.val (.inr 0),x.val (.inr 1)) = cf31COneTwoGroundCollarToPrinted31 (d,θ) := by
  intro w
  let q := cf31COneTwoGroundPairCollarRadius31 d
  let u := Real.cos θ
  let v := cf31COneTwoGroundCollarV31 θ
  have hq : 0 < q := cf31COneTwoGroundCollarRadius_posOn31 d hd.le hD
  have hv : 0 < v := cf31COneTwoGroundCollarV_pos31 θ h₀ hπ
  have E := cf31COneTwoGroundCollarAnglePoint_read31 d θ hd.le hD ⟨h₀.le,hπ.le⟩
  have eX : cf31COneTwoParentX31 w.val = q*u :=
    congrArg (fun t : CF31COneTwoGroundPairParentScalar31 => t.1) E
  have eH : cf31COneTwoParentH31 w.val = q*v :=
    congrArg (fun t : CF31COneTwoGroundPairParentScalar31 => t.2.1) E
  have eD : cf31COneTwoParentD31 w.val = d :=
    congrArg (fun t : CF31COneTwoGroundPairParentScalar31 => t.2.2) E
  have hH : 0 < cf31COneTwoParentH31 w.val := eH.symm ▸ mul_pos hq hv
  have hD' : 0 < cf31COneTwoParentD31 w.val := eD.symm ▸ hd
  refine ⟨hH,hD',?_⟩
  refine (cf31COneTwoGroundPairChi_nativeInterior31
    (cf31COneTwoParentX31 w.val) (cf31COneTwoParentH31 w.val)
    (cf31COneTwoParentD31 w.val) hH hD').trans ?_
  rw [eX,eH,eD]
  change (-(q*u+d/2)/(q*v),-(q*u+d/2)/(q*v)+d/(q*v)) =
    (-u/v-(1/2:ℝ)*(d/q*v⁻¹),-u/v+(1/2:ℝ)*(d/q*v⁻¹))
  have e₀ : -(q*u+d/2)/(q*v) = -u/v-(1/2:ℝ)*(d/q*v⁻¹) := by
    field_simp [hq.ne',hv.ne']
    ring
  have eρ : d/(q*v) = d/q*v⁻¹ := by
    field_simp [hq.ne',hv.ne']
  rw [e₀,eρ]
  exact Prod.ext rfl (by ring)

private theorem cf31COneTwoGroundCollarGapRatio_hasDerivAt31 :
    HasDerivAt cf31COneTwoGroundCollarGapRatio31 (1:ℝ) (0:ℝ) := by
  let q := cf31COneTwoGroundPairCollarRadius31
  have hq₀ : q 0 = 1 := by norm_num [q,cf31COneTwoGroundPairCollarRadius31]
  have hN : DifferentiableAt ℝ (fun d : ℝ => 1-d^2/2) (0:ℝ) :=
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub
      (((hasDerivAt_id' (0:ℝ)).fun_pow 2).div_const 2)).differentiableAt
  have hq : DifferentiableAt ℝ q (0:ℝ) := hN.sqrt (by norm_num)
  have h := (hasDerivAt_id' (0:ℝ)).fun_div hq.hasDerivAt (show q 0 ≠ 0 by rw [hq₀]; exact one_ne_zero)
  refine h.congr_deriv ?_
  change (1*q 0-0*deriv q 0)/(q 0)^2=1
  rw [hq₀]
  ring

theorem cf31COneTwoGroundCollarChi_hasDerivAt31 (θ : ℝ)
    (hv : 0 < cf31COneTwoGroundCollarV31 θ) :
    HasDerivAt cf31COneTwoGroundCollarChi31 (cf31COneTwoGroundCollarRate31 θ) θ := by
  let b := Real.sqrt (1/2:ℝ)
  let v := cf31COneTwoGroundCollarV31 θ
  have hV : HasDerivAt cf31COneTwoGroundCollarV31 (b*Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul b
  have hC := ((Real.hasDerivAt_cos θ).neg).fun_div hV hv.ne'
  refine hC.congr_deriv ?_
  change (-(-Real.sin θ)*v-(-Real.cos θ)*(b*Real.cos θ))/v^2 = b/v^2
  apply congrArg (fun a : ℝ => a/v^2)
  change -(-Real.sin θ)*(b*Real.sin θ)-(-Real.cos θ)*(b*Real.cos θ) = b
  calc
    _ = b*((Real.sin θ)^2+(Real.cos θ)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

/-- The two columns are the actual ambient derivative of the
original ordered coordinate read at D=0. Apply the outward vector
(-1,0) first, without moving the tangent or the graph labels. -/
theorem cf31COneTwoGroundCollarToPrinted_outwardDet31 (θ : ℝ)
    (hv : 0 < cf31COneTwoGroundCollarV31 θ) :
    let L := fderiv ℝ cf31COneTwoGroundCollarToPrinted31 ((0:ℝ),θ)
    (!![(L (-1,0)).1,(L (0,1)).1;(L (-1,0)).2,(L (0,1)).2] :
      Matrix (Fin 2) (Fin 2) ℝ).det =
        (cf31COneTwoGroundCollarV31 θ)⁻¹ * cf31COneTwoGroundCollarRate31 θ := by
  intro L
  let p : ℝ × ℝ := (0,θ)
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let v := cf31COneTwoGroundCollarV31 θ
  let t := cf31COneTwoGroundCollarRate31 θ
  let J := v⁻¹ • A
  let T := t • B
  have hA : HasFDerivAt (fun z : ℝ × ℝ => z.1) A p := hasFDerivAt_fst
  have hB : HasFDerivAt (fun z : ℝ × ℝ => z.2) B p := hasFDerivAt_snd
  have hτ : HasFDerivAt (fun z : ℝ × ℝ => cf31COneTwoGroundCollarGapRatio31 z.1) A p := by
    simpa only [Function.comp_def,one_smul] using
      (cf31COneTwoGroundCollarGapRatio_hasDerivAt31.comp_hasFDerivAt p hA)
  have hV : HasDerivAt cf31COneTwoGroundCollarV31 (Real.sqrt (1/2:ℝ)*Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul _
  let W : ℝ → ℝ := fun z => (cf31COneTwoGroundCollarV31 z)⁻¹
  let c := deriv W θ
  have hI : DifferentiableAt ℝ W θ :=
    (hasDerivAt_inv hv.ne').differentiableAt.comp θ hV.differentiableAt
  have hW : HasDerivAt W c p.2 := hI.hasDerivAt
  have hInv : HasFDerivAt (W ∘ (fun z : ℝ × ℝ => z.2)) (c • B) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := W) (f := fun z : ℝ × ℝ => z.2) p hW hB
  have hρ : HasFDerivAt (fun z : ℝ × ℝ => cf31COneTwoGroundCollarGapRatio31 z.1 *
      (cf31COneTwoGroundCollarV31 z.2)⁻¹) J p := by
    have e : cf31COneTwoGroundCollarGapRatio31 0=0 := zero_div _
    have h := hτ.fun_mul hInv
    change HasFDerivAt _ (cf31COneTwoGroundCollarGapRatio31 0 • (c • B) + v⁻¹ • A) p at h
    rw [e,zero_smul,zero_add] at h
    exact h
  have hχ₀ : HasDerivAt cf31COneTwoGroundCollarChi31 t p.2 :=
    cf31COneTwoGroundCollarChi_hasDerivAt31 θ hv
  have hχ : HasFDerivAt (cf31COneTwoGroundCollarChi31 ∘ (fun z : ℝ × ℝ => z.2)) T p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := cf31COneTwoGroundCollarChi31)
      (f := fun z : ℝ × ℝ => z.2) p hχ₀ hB
  have h : HasFDerivAt cf31COneTwoGroundCollarToPrinted31
      ((T-(1/2:ℝ) • J).prod (T+(1/2:ℝ) • J)) p :=
    (hχ.sub (hρ.const_mul (1/2:ℝ))).prodMk (hχ.add (hρ.const_mul (1/2:ℝ)))
  have e := h.fderiv
  change L = _ at e
  rw [e,Matrix.det_fin_two_of]
  change (t*0-(1/2:ℝ)*(v⁻¹*(-1)))*(t*1+(1/2:ℝ)*(v⁻¹*0)) -
    (t*1-(1/2:ℝ)*(v⁻¹*0))*(t*0+(1/2:ℝ)*(v⁻¹*(-1))) = v⁻¹*t
  ring

theorem cf31COneTwoGroundCollarToPrinted_outwardPos31 (θ : ℝ)
    (h₀ : 0 < θ) (hπ : θ < Real.pi) :
    let L := fderiv ℝ cf31COneTwoGroundCollarToPrinted31 ((0:ℝ),θ)
    0 < (!![(L (-1,0)).1,(L (0,1)).1;(L (-1,0)).2,(L (0,1)).2] :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
  intro L
  have hv := cf31COneTwoGroundCollarV_pos31 θ h₀ hπ
  change 0 < (!![(L (-1,0)).1,(L (0,1)).1;(L (-1,0)).2,(L (0,1)).2] :
    Matrix (Fin 2) (Fin 2) ℝ).det
  rw [cf31COneTwoGroundCollarToPrinted_outwardDet31 θ hv]
  exact mul_pos (inv_pos.mpr hv)
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hv 2))

#print axioms cf31COneTwoGroundCollarAnglePoint_read31
#print axioms cf31COneTwoGroundCollarToPrinted_native31
#print axioms cf31COneTwoGroundCollarChi_hasDerivAt31
#print axioms cf31COneTwoGroundCollarToPrinted_outwardDet31
#print axioms cf31COneTwoGroundCollarToPrinted_outwardPos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
