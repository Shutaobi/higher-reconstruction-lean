import D5ActualKMSpinPlusWallMixedOldVRead

/-! Every Cartan coefficient of the actual original mixed OldVDenseU
has precisely the V-line read on the genuine reciprocal source.
In particular, the old normalized V ratio is not a new variable. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem actualKMSpinPlusWallOriginalUSixthVRead_base (a : OldUBase K) :
    actualKMSpinPlusWallOriginalUSixthVRead K (universalSixthBaseRead K a) =
      actualKMSpinPlusWallUMixedBase K (actualKMSpinPlusWallUSixthBaseRead K a) :=
  (actualKMSpinPlusWallOriginalUSixthVRead_sixth K (oldUBaseToPu K a)).trans
    (actualKMSpinPlusWallOriginalUSixthToMixed_base K a)

theorem actualKMSpinPlusWallOriginalUSixthVRead_reciprocal :
    actualKMSpinPlusWallOriginalUSixthVRead K (universalSixthVReciprocal K) =
      actualKMSpinPlusWallUMixedInvU K := by
  let f := actualKMSpinPlusWallOriginalUSixthVRead K
  let u := actualKMSpinPlusWallUMixedBase K Polynomial.X
  let v := f (universalSixthVReciprocal K)
  let w := actualKMSpinPlusWallUMixedInvU K
  have h0 : f (universalSixthBaseRead K (oldUV K)) = u :=
    (actualKMSpinPlusWallOriginalUSixthVRead_base K (oldUV K)).trans
      (congrArg (fun z => actualKMSpinPlusWallUMixedBase K z) (actualKMSpinPlusWallUSixthBaseRead_u K))
  have h1 : u * v = 1 := by
    change u * f (universalSixthVReciprocal K) = 1
    rw [← h0, ← map_mul, universalSixth_V_mul_reciprocal, map_one]
  have h2 : w * u = 1 := (mul_comm _ _).trans (actualKMSpinPlusWallUMixed_u_mul_inv K)
  calc
    _ = (w * u) * v := by rw [h2, one_mul]
    _ = w * (u * v) := mul_assoc _ _ _
    _ = _ := by rw [h1, mul_one]

private theorem actualKMSpinPlusWallMixedCartanMap :
    (actualKMSpinPlusWallOriginalUSixthVRead K).comp (universalOldVCartanToSixth K) =
      (actualKMSpinPlusWallVLineToMixed K).comp (actualKMSpinPlusWallCoeff K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change actualKMSpinPlusWallOriginalUSixthVRead K (universalOldVCartanToSixth K (MvPolynomial.C a)) =
      actualKMSpinPlusWallVLineToMixed K (actualKMSpinPlusWallCoeff K (MvPolynomial.C a))
    have h0 : universalOldVCartanToSixth K (MvPolynomial.C a) =
        universalSixthBaseRead K (MvPolynomial.C a) := MvPolynomial.eval₂Hom_C _ _ _
    have hU : actualKMSpinPlusWallUSixthBaseRead K (MvPolynomial.C a) =
        C (actualKMSpinPlusWallRead K (MvPolynomial.C a)) := MvPolynomial.eval₂Hom_C _ _ _
    have hV : actualKMSpinPlusWallCoeff K (MvPolynomial.C a) =
        C (actualKMSpinPlusWallRead K (MvPolynomial.C a)) := MvPolynomial.eval₂Hom_C _ _ _
    rw [h0, actualKMSpinPlusWallOriginalUSixthVRead_base, hU, hV, actualKMSpinPlusWallVLineToMixed_C]
  · intro a
    change actualKMSpinPlusWallOriginalUSixthVRead K (universalOldVCartanToSixth K (MvPolynomial.X a)) =
      actualKMSpinPlusWallVLineToMixed K (actualKMSpinPlusWallCoeff K (MvPolynomial.X a))
    cases a with
    | none =>
      rw [universalOldVCartanToSixth_U, actualKMSpinPlusWallOriginalUSixthVRead_reciprocal, actualKMSpinPlusWallCoeff_X]
      exact (actualKMSpinPlusWallVLineToMixed_X K).symm
    | some a =>
      rw [universalOldVCartanToSixth_root, actualKMSpinPlusWallOriginalUSixthVRead_base,
        actualKMSpinPlusWallUSixthBaseRead_root, actualKMSpinPlusWallCoeff_X]
      exact (actualKMSpinPlusWallVLineToMixed_C K _).symm

theorem actualKMSpinPlusWallMixedOldVRead_cartan (a : W4Universal.Cartan K) :
    actualKMSpinPlusWallMixedOldVRead K (exactOldVDenseUCartan K a) =
      actualKMSpinPlusWallVLineToMixed K (actualKMSpinPlusWallCoeff K a) :=
  (congrArg (fun z : OldUPrincipalV K => actualKMSpinPlusWallOriginalUSixthVRead K z)
    (exactReciprocalSixthCommonEquiv_inv_cartan K a)).trans (DFunLike.congr_fun (actualKMSpinPlusWallMixedCartanMap K) a)

#print axioms actualKMSpinPlusWallOriginalUSixthVRead_reciprocal
#print axioms actualKMSpinPlusWallMixedOldVRead_cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
