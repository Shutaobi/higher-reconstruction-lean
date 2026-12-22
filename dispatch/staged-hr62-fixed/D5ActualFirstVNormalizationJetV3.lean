import D5ActualFirstWireVSecondPolynomial
import D5ActualMvPolynomialRelativeJet

/-! Three labeled coordinates of the actual first-v normalization
before its remaining hypersurface quotient. The original
retained Ŷ gets translated by a polynomial of U,Ẑ,b, and
Y′=Ẑ+U². The three relative tangent columns keep all bᵢ fixed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]

private def firstVNormCoeffDirection (du dz : R) : OldUParam → R
  | .v => du
  | .z => dz
  | .root _ => 0

def firstVNormalizationJet (g : OldUBase K →+* R) (y dy du dz : R) :
    Polynomial (OldUBase K) →+* TrivSqZeroExt R R :=
  Polynomial.eval₂RingHom (actualMvJet g (firstVNormCoeffDirection du dz))
    ((y,dy) : TrivSqZeroExt R R)

private theorem firstVNormJet_C (g : OldUBase K →+* R) (y dy du dz : R) (a : OldUBase K) :
    firstVNormalizationJet K g y dy du dz (Polynomial.C a) =
      actualMvJet g (firstVNormCoeffDirection du dz) a :=
  Polynomial.eval₂_C _ _
private theorem firstVNormJet_free (g : OldUBase K →+* R) (y dy du dz : R) :
    firstVNormalizationJet K g y dy du dz Polynomial.X = (y,dy) :=
  Polynomial.eval₂_X _ _

private theorem firstVNormJet_zero_base (g : OldUBase K →+* R) (a : OldUBase K) :
    actualMvJet g (firstVNormCoeffDirection (0 : R) 0) a = TrivSqZeroExt.inl (g a) := by
  let f := (TrivSqZeroExt.inlHom R R).comp g
  have e : actualMvJet g (firstVNormCoeffDirection (0 : R) 0) = f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact actualMvJet_C g _ c
    · intro j
      change actualMvJet g (firstVNormCoeffDirection (0 : R) 0) (MvPolynomial.X j) =
        TrivSqZeroExt.inl (g (MvPolynomial.X j))
      rw [actualMvJet_X]
      cases j <;> rfl
  exact RingHom.congr_fun e a

theorem firstVNormJet_xPrime_dY (g : OldUBase K →+* R) (y : R) :
    (firstVNormalizationJet K g y 1 0 0 (firstVActualXPrimePoly K)).snd = 1 := by
  rw [firstVActualXPrimePoly, map_add, map_sub, firstVNormJet_free,
    firstVNormJet_C, firstVNormJet_C, firstVNormJet_zero_base, firstVNormJet_zero_base]
  change (1 - 0) + 0 = (1 : R)
  simp

theorem firstVNormJet_ratio (g : OldUBase K →+* R) (y dy du dz : R) :
    (firstVNormalizationJet K g y dy du dz (Polynomial.C (oldUV K))).snd = du := by
  have h : firstVNormalizationJet K g y dy du dz (Polynomial.C (oldUV K)) =
      ((g (oldUV K),du) : TrivSqZeroExt R R) :=
    (firstVNormJet_C K g y dy du dz (oldUV K)).trans (actualMvJet_X g _ .v)
  exact congrArg TrivSqZeroExt.snd h

theorem firstVNormJet_yPrime (g : OldUBase K →+* R) (y dy du dz : R) :
    (firstVNormalizationJet K g y dy du dz (firstVActualYPrimePoly K)).snd =
      dz + (g (oldUV K) * du + g (oldUV K) * du) := by
  rw [firstVActualYPrimePoly, firstVNormJet_C, pow_two, map_add, map_mul]
  have hV : actualMvJet g (firstVNormCoeffDirection du dz) (oldUV K) =
      ((g (oldUV K),du) : TrivSqZeroExt R R) :=
    actualMvJet_X g _ .v
  have hZ : actualMvJet g (firstVNormCoeffDirection du dz) (oldUZ K) =
      ((g (oldUZ K),dz) : TrivSqZeroExt R R) :=
    actualMvJet_X g _ .z
  rw [TrivSqZeroExt.snd_add, actualJet_snd_mul, hV, hZ]
  simp only [TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]

#print axioms firstVNormJet_xPrime_dY
#print axioms firstVNormJet_ratio
#print axioms firstVNormJet_yPrime
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
