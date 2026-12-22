import HROriginalKMOriginalResidualOffRecover

/-! A literal section of the original residual pivot on the base
principal open where its two outer coefficients are units. The
selected pivot factor itself is not inverted. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffSection

open W4Universal HROriginalResidualOffRecover
universe u
variable (K : Type u) [Field K]
variable (r : Fin 5)

local instance offVBaseRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance offVPivotRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)

def offPivotOtherDen : OldVChart K := offPivotAlpha K r * offPivotBeta K r

abbrev OffPivotOtherOpen := Localization.Away (offPivotOtherDen K r)

def offPivotRead : OldVChart K →+* OffPivotOtherOpen K r := algebraMap _ _

def offPivotAlphaInv : OffPivotOtherOpen K r :=
  offPivotRead K r (offPivotBeta K r) *
    IsLocalization.Away.invSelf (S := OffPivotOtherOpen K r) (offPivotOtherDen K r)

def offPivotBetaInv : OffPivotOtherOpen K r :=
  offPivotRead K r (offPivotAlpha K r) *
    IsLocalization.Away.invSelf (S := OffPivotOtherOpen K r) (offPivotOtherDen K r)

theorem offPivotAlphaInv_mul :
    offPivotRead K r (offPivotAlpha K r) * offPivotAlphaInv K r = 1 := by
  rw [offPivotAlphaInv, ← mul_assoc, ← map_mul]
  exact IsLocalization.Away.mul_invSelf (S := OffPivotOtherOpen K r) (offPivotOtherDen K r)

theorem offPivotBetaInv_mul :
    offPivotRead K r (offPivotBeta K r) * offPivotBetaInv K r = 1 := by
  rw [offPivotBetaInv, ← mul_assoc, mul_comm (offPivotRead K r (offPivotBeta K r)), ← map_mul]
  exact IsLocalization.Away.mul_invSelf (S := OffPivotOtherOpen K r) (offPivotOtherDen K r)

def offPivotRecoveredP : OffPivotOtherOpen K r := offPivotRead K r (oldVX K) * offPivotAlphaInv K r
def offPivotRecoveredQ : OffPivotOtherOpen K r := offPivotRead K r (oldVY K) * offPivotBetaInv K r

theorem offPivotRecovered_relation :
    offPivotRecoveredP K r * offPivotRecoveredQ K r = offPivotRead K r (offPivotMiddle K r) := by
  apply recoverPivotMul _ _ _ _ _ _ _ (offPivotAlphaInv_mul K r) (offPivotBetaInv_mul K r)
  rw [← map_mul, ← map_mul, ← map_mul, oldVActualXY_factor_at K r]

private def recoveredVar : Bool → OffPivotOtherOpen K r
  | false => offPivotRecoveredP K r
  | true => offPivotRecoveredQ K r

private def recoveredRaw : PivotPoly K →+* OffPivotOtherOpen K r :=
  MvPolynomial.eval₂Hom ((offPivotRead K r).comp (oldVCoeff K)) (recoveredVar K r)

private theorem recoveredRaw_kills :
    pivotAtIdeal K r ≤ RingHom.ker (recoveredRaw K r) := by
  apply Ideal.span_le.mpr
  intro e he
  have h : e = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K r) :=
    Set.mem_singleton_iff.mp he
  rw [h]
  apply RingHom.mem_ker.mpr
  simp only [recoveredRaw, map_mul, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    recoveredVar, RingHom.comp_apply, offPivotRecovered_relation, offPivotMiddle, sub_self]

def offPivotSection : EAt K r →+* OffPivotOtherOpen K r :=
  Ideal.Quotient.lift (pivotAtIdeal K r) (recoveredRaw K r)
    (fun _ h => RingHom.mem_ker.mp (recoveredRaw_kills K r h))

theorem offPivotSection_C (a : Cartan K) :
    offPivotSection K r (eAtCoeff K r a) = offPivotRead K r (oldVCoeff K a) := by
  simp only [offPivotSection, eAtCoeff, eAtMk, RingHom.comp_apply, Ideal.Quotient.lift_mk,
    recoveredRaw, MvPolynomial.eval₂Hom_C]

theorem offPivotSection_P : offPivotSection K r (pAt K r) = offPivotRecoveredP K r := by
  simp only [offPivotSection, pAt, eAtMk, Ideal.Quotient.lift_mk, recoveredRaw,
    MvPolynomial.eval₂Hom_X', recoveredVar]

theorem offPivotSection_Q : offPivotSection K r (qAt K r) = offPivotRecoveredQ K r := by
  simp only [offPivotSection, qAt, eAtMk, Ideal.Quotient.lift_mk, recoveredRaw,
    MvPolynomial.eval₂Hom_X', recoveredVar]

theorem offPivotSection_alpha :
    offPivotSection K r (oldToResidual K r (offPivotAlpha K r)) = offPivotRead K r (offPivotAlpha K r) := by
  rw [offPivotAlpha_reads, offPivotAlpha, map_neg, map_mul, map_ofNat, offPivotSection_C]
  simp only [map_neg, map_mul, map_ofNat]

theorem offPivotSection_beta :
    offPivotSection K r (oldToResidual K r (offPivotBeta K r)) = offPivotRead K r (offPivotBeta K r) := by
  rw [offPivotBeta_reads, offPivotSection_C]
  rfl

theorem offPivotSection_old :
    (offPivotSection K r).comp (oldToResidual K r) = offPivotRead K r := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change offPivotSection K r (oldToResidual K r (oldVCoeff K a)) = offPivotRead K r (oldVCoeff K a)
    rw [oldToResidual_C, offPivotSection_C]
  · intro j
    cases j
    · change offPivotSection K r (oldToResidual K r (oldVX K)) = offPivotRead K r (oldVX K)
      rw [offPivotX_reads, map_mul, offPivotSection_alpha, offPivotSection_P]
      exact recoverPivotFirst _ _ _ (offPivotAlphaInv_mul K r)
    · change offPivotSection K r (oldToResidual K r (oldVY K)) = offPivotRead K r (oldVY K)
      rw [offPivotY_reads, map_mul, offPivotSection_beta, offPivotSection_Q]
      exact recoverPivotSecond _ _ _ (offPivotBetaInv_mul K r)

#print axioms offPivotAlphaInv_mul
#print axioms offPivotBetaInv_mul
#print axioms offPivotRecovered_relation
#print axioms offPivotSection_C
#print axioms offPivotSection_P
#print axioms offPivotSection_Q
#print axioms offPivotSection_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffSection
