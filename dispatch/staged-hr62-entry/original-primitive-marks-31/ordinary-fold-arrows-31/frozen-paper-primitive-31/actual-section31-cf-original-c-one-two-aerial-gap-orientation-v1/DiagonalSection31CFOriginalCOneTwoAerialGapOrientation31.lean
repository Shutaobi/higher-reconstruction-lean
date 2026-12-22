import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapRange31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundGaugeNormalize31
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Orientation of the three actual aerial-only gap charts, in the
order "inward height b, ordered inserted real point a". The actual
projected interior is still the original printed first-aerial gauge
with ordered ground slots (0,1). The column swap and outward
normal are distinct minus signs, so the face orientation is +da. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

/-- This is the literal weight input on the chosen positive part of
each gap chart, not only a formal permutation of two real variables. -/
theorem cf31COneTwoAerialGapInterior_printedRead31 (a b : ℝ) (hb : 0 < b) :
    let p := cf31COneTwoAerialGapParent31 (a,b)
    let hH : 0 < p.2.1 := div_pos hb (cf31COneTwoAerialGapQ_pos31 (a,b))
    let hD : 0 < p.2.2 := div_pos zero_lt_one (cf31COneTwoAerialGapQ_pos31 (a,b))
    let U := cf31COneTwoParentPositiveConfig31 p.1 p.2.1 p.2.2 hH hD
    let C := (cfNormalizeAffine31 U).val
    (C (.inr 0),C (.inr 1)) = cf31COneTwoGroundGaugeToAerial31 (a,b) := by
  intro p hH hD U C
  have h := cf31COneTwoParentPositive_groundGaugeNormalize31 p.1 p.2.1 p.2.2 hH hD
  change (C (.inr 0),C (.inr 1)) =
    cf31COneTwoGroundGaugeToAerial31 ((p.1+p.2.2/2)/p.2.2,p.2.1/p.2.2) at h
  refine h.trans ?_
  apply congrArg cf31COneTwoGroundGaugeToAerial31
  have e := cf31COneTwoAerialGapParent_read31 (a,b)
  let q := cf31COneTwoAerialGapQ31 (a,b)
  have hq : q ≠ 0 := (cf31COneTwoAerialGapQ_pos31 (a,b)).ne'
  have h' : (p.1/p.2.2+1/2,p.2.1/p.2.2) = (a,b) := e
  have ee : (p.1+p.2.2/2)/p.2.2 = p.1/p.2.2+1/2 := by
    change (((a-1/2)/q)+(1/q)/2)/(1/q) = ((a-1/2)/q)/(1/q)+1/2
    field_simp [hq] <;> ring
  rw [ee]
  exact h'

/-- Ambient extension of the actual read on b>0. Coordinates are
now (b,a), with the true inward normal first. -/
def cf31COneTwoAerialGapToPrinted31 (z : ℝ × ℝ) : ℝ × ℝ :=
  cf31COneTwoGroundGaugeToAerial31 (z.2,z.1)

theorem cf31COneTwoAerialGapToPrinted_columns31 (a b : ℝ) (hb : b ≠ 0) :
    let L := fderiv ℝ cf31COneTwoAerialGapToPrinted31 (b,a)
    L (1,0) = (a/b^2,(a-1)/b^2) ∧ L (0,1) = (-1/b,-1/b) := by
  intro L
  let M := fderiv ℝ cf31COneTwoGroundGaugeToAerial31 (a,b)
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hs : HasFDerivAt (fun z : ℝ × ℝ => (z.2,z.1)) S (b,a) :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a,b) :=
    hasFDerivAt_snd
  have hx : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (a,b) :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (fun _ : ℝ × ℝ => (1:ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (a,b) :=
    hasFDerivAt_const (1:ℝ) (a,b)
  have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-(b^2)⁻¹) b := hasDerivAt_inv hb
  have hh := hi.hasFDerivAt.comp (a,b) hy
  have hRecip : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2⁻¹) (a,b) := hh.differentiableAt
  have hF : DifferentiableAt ℝ cf31COneTwoGroundGaugeToAerial31 (a,b) := by
    change DifferentiableAt ℝ (fun z : ℝ × ℝ => (-z.1/z.2,(1-z.1)/z.2)) (a,b)
    have get1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => -z.1*z.2⁻¹) (a,b) :=
      (hx.differentiableAt.neg).mul hRecip
    have get2 : DifferentiableAt ℝ (fun z : ℝ × ℝ => (1-z.1)*z.2⁻¹) (a,b) :=
      (h1.differentiableAt.sub hx.differentiableAt).mul hRecip
    simpa only [div_eq_mul_inv] using get1.prodMk get2
  have hFM : HasFDerivAt cf31COneTwoGroundGaugeToAerial31 M (a,b) := hF.hasFDerivAt
  have hComp : HasFDerivAt cf31COneTwoAerialGapToPrinted31 (M.comp S) (b,a) :=
    hFM.comp (b,a) hs
  have e := hComp.fderiv
  change L = M.comp S at e
  obtain ⟨hA,hB⟩ := cf31COneTwoGroundGaugeToAerial_columns31 a b hb
  rw [e]
  change M ((S (1,0))) = _ ∧ M ((S (0,1))) = _
  have e1 : S (1,0) = (0,1) := rfl
  have e2 : S (0,1) = (1,0) := rfl
  rw [e1,e2]
  exact ⟨hB,hA⟩

theorem cf31COneTwoAerialGapToPrinted_signedDet31 (a b : ℝ) (hb : 0 < b) :
    let L := fderiv ℝ cf31COneTwoAerialGapToPrinted31 (b,a)
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(L (1,0)).1,(L (0,1)).1;(L (1,0)).2,(L (0,1)).2]
    J.det = -(1/b^3) ∧ 0 < -J.det := by
  intro L J
  obtain ⟨eb,ea⟩ := cf31COneTwoAerialGapToPrinted_columns31 a b hb.ne'
  have e : J.det = -(1/b^3) := by
    change (!![(L (1,0)).1,(L (0,1)).1;(L (1,0)).2,(L (0,1)).2] :
      Matrix (Fin 2) (Fin 2) ℝ).det = -(1/b^3)
    change L (1,0) = _ at eb
    change L (0,1) = _ at ea
    rw [eb,ea,Matrix.det_fin_two_of]
    field_simp [hb.ne'] <;> ring
  refine ⟨e,?_⟩
  rw [e,neg_neg]
  exact div_pos zero_lt_one (pow_pos hb 3)

#print axioms cf31COneTwoAerialGapInterior_printedRead31
#print axioms cf31COneTwoAerialGapToPrinted_columns31
#print axioms cf31COneTwoAerialGapToPrinted_signedDet31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
