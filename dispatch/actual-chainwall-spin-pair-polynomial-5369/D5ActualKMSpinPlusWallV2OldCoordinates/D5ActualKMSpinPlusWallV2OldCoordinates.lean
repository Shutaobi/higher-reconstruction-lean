import D5ActualKMSpinPlusWallV2Affine

/-! The actual X′ and Y′ old V reads of the q₂=1 affine map
over the fixed plus wall; these are normalized coordinates, not yet
a constancy assertion for all original Wire coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinV2Prefix : prefixAt K (2 : Fin 5) = ell K 0 * ell K 1 := by
  change ((if (0 : Fin 5) < 2 then ell K 0 else 1) * (if (1 : Fin 5) < 2 then ell K 1 else 1) *
    (if (2 : Fin 5) < 2 then ell K 2 else 1) * (if (3 : Fin 5) < 2 then ell K 3 else 1) *
    (if (4 : Fin 5) < 2 then ell K 4 else 1)) = _
  simp (disch := decide)

private theorem actualKMSpinV2Suffix : suffixAt K (2 : Fin 5) = ell K 3 * ell K 4 := by
  change ((if (2 : Fin 5) < 0 then ell K 0 else 1) * (if (2 : Fin 5) < 1 then ell K 1 else 1) *
    (if (2 : Fin 5) < 2 then ell K 2 else 1) * (if (2 : Fin 5) < 3 then ell K 3 else 1) *
    (if (2 : Fin 5) < 4 then ell K 4 else 1)) = _
  simp (disch := decide)

theorem actualKMSpinPlusWallPivot_oldX :
    actualKMSpinPlusWallPivotRead K (oldXAt K 2) =
      -(2 * (actualKMSpinPlusWallCoeff K (ell K 0) * actualKMSpinPlusWallCoeff K (ell K 1)) *
        actualKMSpinPlusWallCoeff K (ell K 2)) := by
  simp only [oldXAt, map_neg, map_mul, map_ofNat, actualKMSpinPlusWallPivotRead_p,
    actualKMSpinPlusWallPivotRead_coeff, actualKMSpinV2Prefix]

theorem actualKMSpinPlusWallPivot_oldY :
    actualKMSpinPlusWallPivotRead K (oldYAt K 2) =
      Polynomial.X ^ 2 - Polynomial.C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5))) ^ 2) := by
  rw [oldYAt, map_mul, actualKMSpinPlusWallPivotRead_q, one_mul, actualKMSpinPlusWallPivotRead_coeff,
    actualKMSpinV2Suffix, map_mul, actualKMSpinPlusWallCoeff_last_two]

#print axioms actualKMSpinPlusWallPivot_oldX
#print axioms actualKMSpinPlusWallPivot_oldY
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
