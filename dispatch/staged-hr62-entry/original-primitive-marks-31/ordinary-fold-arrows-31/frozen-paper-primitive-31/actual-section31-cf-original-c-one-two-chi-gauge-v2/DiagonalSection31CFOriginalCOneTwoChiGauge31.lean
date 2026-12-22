import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveTripleRead31
import HigherReconstruction.HRMarkedCFAffineDomain31
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact original first-aerial coordinates in the two types of
nonzero open boundary charts of C⁺₁,₂. The ground collision uses the
literal first-aerial ground gap. The aerial--target collision uses
the height in the ordered two-ground gauge. Both use the same ground
coordinate χ on the retained C⁺₁,₁, never a replacement compact space.
The determinant is calculated on the actual strict interior; its
constant sign gives the outward-first orientation along the facet. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundPairChiToPrinted31 (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2,p.2+p.1)

def cf31COneTwoAerialGroundChiToPrinted31 (j : Fin 2) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2-(j.val:ℝ)*p.1⁻¹, p.2+(1-(j.val:ℝ))*p.1⁻¹)

def cf31COneTwoFrameDet31 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  (!![(L (1,0)).1,(L (0,1)).1;(L (1,0)).2,(L (0,1)).2] : Matrix (Fin 2) (Fin 2) ℝ).det

private theorem cf31COneTwoParentPositive_chiJ31 (j : Fin 2) (X H D : ℝ)
    (hH : 0 < H) (hD : 0 < D) :
    (cfNormalizeAffine31 (cf31COneTwoParentPositiveConfig31 X H D hH hD)).val (.inr j) =
      -(cf31COneTwoParentDelta31 j X D)/H := by
  change (cf31COneTwoParentRawGround31 X D j-X/2)/H =
    -(cf31COneTwoParentDelta31 j X D)/H
  unfold cf31COneTwoParentRawGround31 cf31COneTwoParentDelta31 cf31COneTwoGroundSide31
  apply congrArg (fun z : ℝ => z/H)
  ring

theorem cf31COneTwoGroundPairChi_nativeInterior31 (X H D : ℝ)
    (hH : 0 < H) (hD : 0 < D) :
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    let χ := -(X+D/2)/H
    let x := cfNormalizeAffine31 U
    (x.val (.inr 0),x.val (.inr 1)) = cf31COneTwoGroundPairChiToPrinted31 (D/H,χ) := by
  intro U χ x
  have e₀ : x.val (.inr 0) = -(X+D/2)/H := by
    calc
      _ = -(cf31COneTwoParentDelta31 0 X D)/H := cf31COneTwoParentPositive_chiJ31 0 X H D hH hD
      _ = _ := by
        unfold cf31COneTwoParentDelta31 cf31COneTwoGroundSide31
        rw [show ((0:Fin 2).val : ℝ)=0 by norm_num]
        apply congrArg (fun z : ℝ => z/H)
        ring
  have e₁ : x.val (.inr 1) = -(X-D/2)/H := by
    calc
      _ = -(cf31COneTwoParentDelta31 1 X D)/H := cf31COneTwoParentPositive_chiJ31 1 X H D hH hD
      _ = _ := by
        unfold cf31COneTwoParentDelta31 cf31COneTwoGroundSide31
        rw [show ((1:Fin 2).val : ℝ)=1 by norm_num]
        apply congrArg (fun z : ℝ => z/H)
        ring
  rw [e₀,e₁]
  apply Prod.ext
  · rfl
  · change -(X-D/2)/H = -(X+D/2)/H+D/H
    rw [← add_div]
    apply congrArg (fun z : ℝ => z/H)
    ring

theorem cf31COneTwoAerialGroundChi_nativeInterior31 (j : Fin 2) (X H D : ℝ)
    (hH : 0 < H) (hD : 0 < D) :
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    let χ := -(cf31COneTwoParentDelta31 j X D)/H
    let x := cfNormalizeAffine31 U
    (x.val (.inr 0),x.val (.inr 1)) = cf31COneTwoAerialGroundChiToPrinted31 j (H/D,χ) := by
  intro U χ x
  have e := cf31COneTwoGroundPairChi_nativeInterior31 X H D hH hD
  change (x.val (.inr 0),x.val (.inr 1)) =
    (-(X+D/2)/H,-(X+D/2)/H+D/H) at e
  rw [e]
  unfold cf31COneTwoAerialGroundChiToPrinted31
  apply Prod.ext
  · change -(X+D/2)/H = -(X-(2*(j.val:ℝ)-1)*D/2)/H-(j.val:ℝ)*(H/D)⁻¹
    rw [inv_div,← mul_div_assoc,← sub_div]
    apply congrArg (fun z : ℝ => z/H)
    ring
  · change -(X+D/2)/H+D/H = -(X-(2*(j.val:ℝ)-1)*D/2)/H+(1-(j.val:ℝ))*(H/D)⁻¹
    rw [inv_div,← mul_div_assoc (1-(j.val:ℝ)) D H,
      ← add_div (-(X+D/2)) D H,
      ← add_div (-(X-(2*(j.val:ℝ)-1)*D/2)) ((1-(j.val:ℝ))*D) H]
    apply congrArg (fun z : ℝ => z/H)
    ring

theorem cf31COneTwoGroundPairChi_det31 (p : ℝ × ℝ) :
    cf31COneTwoFrameDet31 (fderiv ℝ cf31COneTwoGroundPairChiToPrinted31 p) = -1 := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA : HasFDerivAt (fun q : ℝ × ℝ => q.1) A p := hasFDerivAt_fst
  have hB : HasFDerivAt (fun q : ℝ × ℝ => q.2) B p := hasFDerivAt_snd
  have h : HasFDerivAt cf31COneTwoGroundPairChiToPrinted31 (B.prod (B+A)) p :=
    hB.prodMk (hB.add hA)
  rw [h.fderiv]
  unfold cf31COneTwoFrameDet31
  rw [Matrix.det_fin_two_of]
  change (0:ℝ)*(1+0)-1*(0+1) = -1
  norm_num

theorem cf31COneTwoAerialGroundChi_det31 (j : Fin 2) (p : ℝ × ℝ) (hb : p.1 ≠ 0) :
    cf31COneTwoFrameDet31 (fderiv ℝ (cf31COneTwoAerialGroundChiToPrinted31 j) p) = 1/p.1^2 := by
  let s : ℝ := j.val
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let c := -(p.1^2)⁻¹
  let L := c • A
  have hA : HasFDerivAt (fun q : ℝ × ℝ => q.1) A p := hasFDerivAt_fst
  have hB : HasFDerivAt (fun q : ℝ × ℝ => q.2) B p := hasFDerivAt_snd
  have hI : HasDerivAt (fun x : ℝ => x⁻¹) c p.1 := hasDerivAt_inv hb
  have H := hI.hasFDerivAt.comp p hA
  have eh : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp A) = L := by
    apply ContinuousLinearMap.ext
    intro q
    change (A q)*c = c*(A q)
    exact mul_comm _ _
  rw [eh] at H
  have hL : HasFDerivAt (fun q : ℝ × ℝ => q.1⁻¹) L p := H
  have hs : HasFDerivAt (fun q : ℝ × ℝ => s*q.1⁻¹) (s • L) p := hL.const_mul s
  have ht : HasFDerivAt (fun q : ℝ × ℝ => (1-s)*q.1⁻¹) ((1-s) • L) p := hL.const_mul (1-s)
  have h : HasFDerivAt (cf31COneTwoAerialGroundChiToPrinted31 j)
      ((B-s • L).prod (B+(1-s) • L)) p :=
    (hB.sub hs).prodMk (hB.add ht)
  rw [h.fderiv]
  change (!![(0-s*(c*1)),1-s*(c*0);0+(1-s)*(c*1),1+(1-s)*(c*0)] :
    Matrix (Fin 2) (Fin 2) ℝ).det = 1/p.1^2
  rw [Matrix.det_fin_two_of]
  dsimp only [c]
  rw [one_div]
  ring

#print axioms cf31COneTwoGroundPairChi_nativeInterior31
#print axioms cf31COneTwoAerialGroundChi_nativeInterior31
#print axioms cf31COneTwoGroundPairChi_det31
#print axioms cf31COneTwoAerialGroundChi_det31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
