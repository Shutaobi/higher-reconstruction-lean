import HROriginalKMOriginalResidualOffY

/-! The first actual pivot over D(X′); only -2 and the requested
X′ become invertible. No residual factor is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffX
open W4Universal HROriginalResidualAffRead HROriginalResidualOffRecover HROriginalResidualOffFactors
universe u
variable (K : Type u) [Field K]
local notation "r" => (0 : Fin 5)

local instance offXOldRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance offXPivotRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)

theorem originalOffX_alpha : offPivotAlpha K r = -2 := by
  simp (disch := decide) only [offPivotAlpha, offPrefix_prod, Fin.prod_univ_five, if_neg, mul_one, map_one]

abbrev OriginalOffX := Localization.Away (oldVX K)

def originalOffXRead : OldVChart K →+* OriginalOffX K := algebraMap _ _

def originalOffXInv : OriginalOffX K :=
  IsLocalization.Away.invSelf (S := OriginalOffX K) (oldVX K)

theorem originalOffX_unit : originalOffXRead K (oldVX K) * originalOffXInv K = 1 :=
  IsLocalization.Away.mul_invSelf (S := OriginalOffX K) (oldVX K)

def originalOffXAlphaInv : OldVChart K :=
  oldVCoeff K (MvPolynomial.C (-(2 : K)⁻¹))

variable [CharZero K]

theorem originalOffX_alpha_unit : offPivotAlpha K r * originalOffXAlphaInv K = 1 := by
  let f : K →+* OldVChart K := (oldVCoeff K).comp MvPolynomial.C
  have h₂ : (2 : K) ≠ 0 := by norm_num
  have ha : f (-2) = offPivotAlpha K r := by
    rw [originalOffX_alpha, map_neg, map_ofNat]
  rw [← ha]
  change f (-2) * f (-(2 : K)⁻¹) = 1
  rw [← map_mul, neg_mul_neg, mul_inv_cancel₀ h₂, map_one]

omit [CharZero K] in
def originalOffXP : OriginalOffX K :=
  originalOffXRead K (oldVX K) * originalOffXRead K (originalOffXAlphaInv K)
omit [CharZero K] in
def originalOffXQ : OriginalOffX K :=
  originalOffXRead K (offPivotAlpha K r) * originalOffXRead K (offPivotMiddle K r) * originalOffXInv K

theorem originalOffXPQ :
    originalOffXP K * originalOffXQ K =
      ((originalOffXRead K).comp (oldVCoeff K)) (ell K r) := by
  have ha : originalOffXRead K (offPivotAlpha K r) * originalOffXRead K (originalOffXAlphaInv K) = 1 := by
    rw [← map_mul, originalOffX_alpha_unit, map_one]
  change originalOffXP K * originalOffXQ K = originalOffXRead K (offPivotMiddle K r)
  unfold originalOffXP originalOffXQ
  calc
    _ = originalOffXRead K (offPivotMiddle K r) *
      (originalOffXRead K (oldVX K) * originalOffXInv K) *
      (originalOffXRead K (offPivotAlpha K r) * originalOffXRead K (originalOffXAlphaInv K)) := by ac_rfl
    _ = _ := by rw [ha, originalOffX_unit, mul_one, mul_one]

def originalOffXSection : EAt K r →+* OriginalOffX K :=
  residualAffineRead K r ((originalOffXRead K).comp (oldVCoeff K)) (originalOffXP K) (originalOffXQ K) (originalOffXPQ K)

theorem originalOffXSection_C (a : Cartan K) :
    originalOffXSection K (eAtCoeff K r a) = originalOffXRead K (oldVCoeff K a) :=
  residualAffineRead_C K r _ _ _ _ a

theorem originalOffXSection_P : originalOffXSection K (pAt K r) = originalOffXP K :=
  residualAffineRead_P K r _ _ _ _

theorem originalOffXSection_Q : originalOffXSection K (qAt K r) = originalOffXQ K :=
  residualAffineRead_Q K r _ _ _ _

theorem originalOffXSection_old :
    (originalOffXSection K).comp (oldToResidual K r) = originalOffXRead K := by
  apply residualAffineRead_fromOld K r
  · change originalOffXRead K (offPivotAlpha K r) * originalOffXP K = originalOffXRead K (oldVX K)
    have ha : originalOffXRead K (offPivotAlpha K r) *
        originalOffXRead K (originalOffXAlphaInv K) = 1 := by
      rw [← map_mul, originalOffX_alpha_unit, map_one]
    exact recoverPivotFirst _ _ _ ha
  · change originalOffXQ K * originalOffXRead K (offPivotBeta K r) = originalOffXRead K (oldVY K)
    unfold originalOffXQ
    calc
      _ = originalOffXRead K (offPivotAlpha K r * offPivotMiddle K r * offPivotBeta K r) *
          originalOffXInv K := by simp only [map_mul]; ac_rfl
      _ = originalOffXRead K (oldVX K * oldVY K) * originalOffXInv K := by
        rw [oldVActualXY_factor_at K r]
      _ = originalOffXRead K (oldVY K) * (originalOffXRead K (oldVX K) * originalOffXInv K) := by
        rw [map_mul]
        ac_rfl
      _ = _ := by rw [originalOffX_unit, mul_one]

#print axioms originalOffX_alpha
#print axioms originalOffX_alpha_unit
#print axioms originalOffXPQ
#print axioms originalOffXSection_C
#print axioms originalOffXSection_P
#print axioms originalOffXSection_Q
#print axioms originalOffXSection_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffX
