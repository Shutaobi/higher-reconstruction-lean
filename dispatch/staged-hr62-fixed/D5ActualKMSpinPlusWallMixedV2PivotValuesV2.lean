import D5ActualKMSpinPlusWallMixedV2PivotRead

/-! The actual V₂ mixed leg has q₂=1 and p₂=ell₂ in the true source
localization. Cancellation uses the original dense Y′ inverse
after proving that the actual suffix reads that same Y′. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
private theorem actualKMSpinPlusWallMixedV2_suffix :
    suffixAt K 2 = ell K 3 * ell K 4 := by
  change ((if (2 : Fin 5) < (0 : Fin 5) then ell K 0 else 1) *
      (if (2 : Fin 5) < (1 : Fin 5) then ell K 1 else 1) *
      (if (2 : Fin 5) < (2 : Fin 5) then ell K 2 else 1) *
      (if (2 : Fin 5) < (3 : Fin 5) then ell K 3 else 1) *
      (if (2 : Fin 5) < (4 : Fin 5) then ell K 4 else 1)) = _
  simp (disch := decide)

theorem actualKMSpinPlusWallMixedV2PivotRead_suffix :
    actualKMSpinPlusWallMixedV2PivotRead K (eAtCoeff K 2 (suffixAt K 2)) =
      actualKMSpinPlusWallMixedOldVRead K (exactOldVDenseU_Y K) := by
  let f := actualKMSpinPlusWallVLineToMixed K
  let c := actualKMSpinPlusWallCoeff K
  let a := (actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)))^2
  calc
    _ = f (c (suffixAt K 2)) := actualKMSpinPlusWallMixedV2PivotRead_coeff K _
    _ = f (c (ell K 3 * ell K 4)) :=
      congrArg (fun z : W4Universal.Cartan K => f (c z)) (actualKMSpinPlusWallMixedV2_suffix K)
    _ = f (X^2 - C a) :=
      congrArg (fun z => f z) ((map_mul c _ _).trans (actualKMSpinPlusWallCoeff_last_two K))
    _ = _ := (actualKMSpinPlusWallMixedOldVRead_Y K).symm

theorem actualKMSpinPlusWallMixedV2PivotRead_q :
    actualKMSpinPlusWallMixedV2PivotRead K (qAt K 2) = 1 := by
  let f := actualKMSpinPlusWallMixedV2PivotRead K
  let a := f (qAt K 2)
  let s := f (eAtCoeff K 2 (suffixAt K 2))
  let u := actualKMSpinPlusWallMixedOldVYInv K
  have hs : s = actualKMSpinPlusWallMixedOldVRead K (exactOldVDenseU_Y K) :=
    actualKMSpinPlusWallMixedV2PivotRead_suffix K
  have hinv : s*u = 1 :=
    (congrArg (fun z : ActualKMSpinPlusWallUMixed K => z*u) hs).trans
      (actualKMSpinPlusWallMixedOldVRead_Y_mul_inv K)
  have he : a*s = s :=
    (map_mul f _ _).symm.trans ((actualKMSpinPlusWallMixedV2PivotRead_Y K).trans hs.symm)
  calc
    _ = (a*s)*u := by rw [mul_assoc, hinv, mul_one]
    _ = 1 := by rw [he, hinv]

theorem actualKMSpinPlusWallMixedV2PivotRead_p :
    actualKMSpinPlusWallMixedV2PivotRead K (pAt K 2) =
      actualKMSpinPlusWallVLineToMixed K (actualKMSpinPlusWallCoeff K (ell K 2)) := by
  calc
    _ = actualKMSpinPlusWallMixedV2PivotRead K (pAt K 2 * qAt K 2) := by
      rw [map_mul, actualKMSpinPlusWallMixedV2PivotRead_q, mul_one]
    _ = actualKMSpinPlusWallMixedV2PivotRead K (eAtCoeff K 2 (ell K 2)) :=
      congrArg (fun z : EAt K 2 => actualKMSpinPlusWallMixedV2PivotRead K z) (universal_residual_pq K 2)
    _ = _ := actualKMSpinPlusWallMixedV2PivotRead_coeff K _

#print axioms actualKMSpinPlusWallMixedV2PivotRead_suffix
#print axioms actualKMSpinPlusWallMixedV2PivotRead_q
#print axioms actualKMSpinPlusWallMixedV2PivotRead_p
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
