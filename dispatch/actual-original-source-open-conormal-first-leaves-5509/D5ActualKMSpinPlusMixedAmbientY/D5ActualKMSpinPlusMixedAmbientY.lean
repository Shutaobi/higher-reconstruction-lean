import D5ActualKMSpinPlusWallMixedV2AmbientCartan
import Mathlib.Tactic.Ring

/-! The equation for the original normal coordinate at the fifth
wall, on the actual ambient U/V overlap. No curve-ideal reduction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u v
variable (K : Type u) [Field K]

def actualKMSpinPlusAmbientRoot (j : Fin 5) : OldVDenseU K :=
  exactOldVDenseUCartan K (MvPolynomial.X (some j))

private theorem actualSpinPlusMixedV2Suffix : suffixAt K (2 : Fin 5) = ell K 3 * ell K 4 := by
  change ((if (2 : Fin 5) < 0 then ell K 0 else 1) * (if (2 : Fin 5) < 1 then ell K 1 else 1) *
    (if (2 : Fin 5) < 2 then ell K 2 else 1) * (if (2 : Fin 5) < 3 then ell K 3 else 1) *
    (if (2 : Fin 5) < 4 then ell K 4 else 1)) = _
  simp (disch := decide)

variable [CharZero K] {R : Type v} [CommRing R] (f : OldVDenseU K →+* R)

theorem actualKMSpinPlusMixedAmbient_Y
    (hWall : f (actualKMSpinPlusAmbientRoot K 3) + f (actualKMSpinPlusAmbientRoot K 4) = 0) :
    (f (exactOldVDenseU_U K))^2 + f (exactOldVDenseU_Z K) =
      f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2)) *
        ((f (exactOldVDenseU_U K))^2 - (f (actualKMSpinPlusAmbientRoot K 3))^2) := by
  let F := f.comp (actualKMSpinPlusWallMixedV2OriginalRing K)
  let G := f.comp (exactOldVDenseUCartan K)
  let v := f (exactOldVDenseU_U K)
  have hCoeff (a : W4Universal.Cartan K) : F (eAtCoeff K 2 a) = G a :=
    congrArg f (actualKMSpinPlusWallMixedV2OriginalRing_coeff K a)
  have hV : G (MvPolynomial.X none) = v := rfl
  have hEll (j : Fin 5) : G (ell K j) = v + f (actualKMSpinPlusAmbientRoot K j) :=
    (map_add G (MvPolynomial.X none) (MvPolynomial.X (some j))).trans (congrArg (fun n => n + _) hV)
  have h4 : f (actualKMSpinPlusAmbientRoot K 4) = -f (actualKMSpinPlusAmbientRoot K 3) := by
    calc
      _ = (f (actualKMSpinPlusAmbientRoot K 3) + f (actualKMSpinPlusAmbientRoot K 4)) -
        f (actualKMSpinPlusAmbientRoot K 3) := by ring
      _ = _ := by rw [hWall, zero_sub]
  calc
    _ = f (exactOldVDenseU_Y K) := by rw [exactOldVDenseU_Z, map_sub, map_pow]; ring
    _ = F (oldYAt K 2) := (congrArg f (actualKMSpinPlusWallMixedV2OriginalRing_Y K)).symm
    _ = F (qAt K 2) * (G (ell K 3) * G (ell K 4)) := by
      rw [oldYAt, map_mul, hCoeff, actualSpinPlusMixedV2Suffix, map_mul]
    _ = _ := by
      rw [hEll 3, hEll 4, h4]
      change F (qAt K 2) * ((v + f (actualKMSpinPlusAmbientRoot K 3)) * (v + -f (actualKMSpinPlusAmbientRoot K 3))) =
        F (qAt K 2) * (v^2 - (f (actualKMSpinPlusAmbientRoot K 3))^2)
      ring

#print axioms actualKMSpinPlusMixedAmbient_Y
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
