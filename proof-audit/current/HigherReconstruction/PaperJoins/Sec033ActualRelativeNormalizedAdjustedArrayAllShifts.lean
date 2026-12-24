import HigherReconstruction.PaperJoins.Sec033ActualRelativeLinearAllIntegerShiftsInverse
import HigherReconstruction.HHBarMonoOddMul

/-! In the same actual Palette frames, one even-period shift is left
multiplication by U (by base U on the odd frame, shift two).
The actual associated-graded map and its inverse commute with those
shifts. Thus the exact adjusted array used by the original gauge is
relative, not just its unadjusted middle comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.HHBarMap
open Clifford
open scoped Classical
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

omit [CharZero k] in
private theorem decodeShiftLinear33 {A X : Type*} [Ring X] [Module k X] [SMulCommClass k X X]
    (D : Letters k (A×ℤ) ≃ₗ[k] X) (s : ℤ) (v : X)
    (h : ∀ a i,D (Finsupp.single (a,i+s) 1)=v*D (Finsupp.single (a,i) 1))
    (x : Letters k (A×ℤ)) : D (shift s x)=v*D x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb,mul_add]
  | single a r =>
    rcases a with ⟨a,i⟩
    rw [show Finsupp.single (a,i) r=r • Finsupp.single (a,i) (1:k) by simp]
    simp only [map_smul,shift_single,mul_smul_comm,h]

namespace Palette
variable (P : Palette k I) (Q : Palette k J)

theorem evenDecodeShiftPeriod33 (x : Letters k (P.S×ℤ)) :
    P.evenFrame.decode (shift 1 x)=U k I * P.evenFrame.decode x := by
  apply decodeShiftLinear33
  intro a i
  have h (j : ℤ) : P.evenFrame.decode (Finsupp.single (a,j) 1)=period k j • a.val := by
    change P.basic.repr.symm (Finsupp.single (a,j) 1)=_
    rw [←P.basic.repr_self (a,j),LinearEquiv.symm_apply_apply,P.basic_eq]
    rfl
  calc
    P.evenFrame.decode (Finsupp.single (a,i+1) 1)=period k (i+1) • a.val := h _
    _=U k I*(period k i • a.val) := by
      change period k (i+1) • a.val =
        (period k 1 • (1:Exterior k I))*(period k i • a.val)
      rw [smul_mul_assoc,one_mul,←mul_smul,periods,add_comm]
    _=U k I*P.evenFrame.decode (Finsupp.single (a,i) 1) := congrArg (fun z=>U k I*z) (h i).symm

theorem oddDecodeShiftPeriod33 (x : Letters k (P.S×ℤ)) :
    P.oddFrame.decode (shift 2 x)=base (U k I)*P.oddFrame.decode x := by
  apply decodeShiftLinear33
  intro a i
  have h (j : ℤ) : P.oddFrame.decode (Finsupp.single (a,j) 1)=side j a.val := by
    change P.odd.repr.symm (Finsupp.single (a,j) 1)=_
    rw [←P.odd.repr_self (a,j),LinearEquiv.symm_apply_apply,P.odd_eq]
  have hU : base (U k I)=side 2 (1:Exterior k I) := by
    rw [show (2:ℤ)=2*1 by decide,side_even]
    rfl
  calc
    P.oddFrame.decode (Finsupp.single (a,i+2) 1)=side (i+2) a.val := h _
    _=base (U k I)*side i a.val := by
      have hs : koszulSign k (2*(P.g a+1))=1 := by
        simpa only [zero_add,HigherReconstruction.BarDesuspension.sign_zero] using
          (HigherReconstruction.BarDesuspension.sign_even (k:=k) 0 (P.g a+1))
      rw [hU,side_mul 2 i (P.g a+1) _ _ (P.repr_sign a),one_mul,hs,one_smul]
      exact congrArg (fun j : ℤ => side j a.val) (add_comm i 2)
    _=base (U k I)*P.oddFrame.decode (Finsupp.single (a,i) 1) :=
      congrArg (fun z=>base (U k I)*z) (h i).symm

theorem evenLinear_fixedPeriodShift33 (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (h : L.e (U k I)=U k J) (x : Letters k (P.S×ℤ)) :
    Taylor.linear P.evenFrame Q.evenFrame L (shift 1 x)=
      shift 1 (Taylor.linear P.evenFrame Q.evenFrame L x) := by
  have E (y : Letters k (P.S×ℤ)) :
      Q.evenFrame.decode (Taylor.linear P.evenFrame Q.evenFrame L y)=L.e (P.evenFrame.decode y) :=
    Q.basic.repr.symm_apply_apply _
  apply Q.evenFrame.decode.injective
  rw [E,P.evenDecodeShiftPeriod33,L.mul,h,Q.evenDecodeShiftPeriod33,E]

theorem oddLinear_fixedPeriodShift33 (L : Unary.Strict (oddWeights k I) (oddWeights k J))
    (h : L.e (base (U k I))=base (U k J)) (x : Letters k (P.S×ℤ)) :
    Taylor.linear P.oddFrame Q.oddFrame L (shift 2 x)=
      shift 2 (Taylor.linear P.oddFrame Q.oddFrame L x) := by
  have E (y : Letters k (P.S×ℤ)) :
      Q.oddFrame.decode (Taylor.linear P.oddFrame Q.oddFrame L y)=L.e (P.oddFrame.decode y) :=
    Q.odd.repr.symm_apply_apply _
  apply Q.oddFrame.decode.injective
  rw [E,P.oddDecodeShiftPeriod33,L.mul,h,Q.oddDecodeShiftPeriod33,E]

theorem relativeEvenAdjusted33 {s : List (P.S×ℤ)→Letters k (P.S×ℤ)}
    {t : List (Q.S×ℤ)→Letters k (Q.S×ℤ)} {c : List (P.S×ℤ)→Letters k (Q.S×ℤ)}
    (a : Taylor.Input P.evenFrame Q.evenFrame c s t)
    (hc : RelativePeriodArray33 1 c) (hunit : HHBarMap.Strict (P.u,0) (Q.u,0) c) :
    RelativePeriodArray33 1 (Taylor.adjusted P.evenFrame Q.evenFrame c a.even.toStrict) :=
  relativeArray_postInverse33 _ 1
    (P.evenLinear_fixedPeriodShift33 Q _ (P.relativeEvenInput_fixedPeriod33 Q a hc hunit)) c hc

theorem relativeOddAdjusted33 {s : List (P.S×ℤ)→Letters k (P.S×ℤ)}
    {t : List (Q.S×ℤ)→Letters k (Q.S×ℤ)} {c : List (P.S×ℤ)→Letters k (Q.S×ℤ)}
    (a : Taylor.Input P.oddFrame Q.oddFrame c s t)
    (hc : RelativePeriodArray33 2 c) (hunit : HHBarMap.Strict (P.u,0) (Q.u,0) c) :
    RelativePeriodArray33 2 (Taylor.adjusted P.oddFrame Q.oddFrame c a.odd.toStrict) :=
  relativeArray_postInverse33 _ 2
    (P.oddLinear_fixedPeriodShift33 Q _ (P.relativeOddInput_fixedPeriod33 Q a hc hunit)) c hc

end Palette
#print axioms Palette.evenDecodeShiftPeriod33
#print axioms Palette.oddDecodeShiftPeriod33
#print axioms Palette.relativeEvenAdjusted33
#print axioms Palette.relativeOddAdjusted33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
