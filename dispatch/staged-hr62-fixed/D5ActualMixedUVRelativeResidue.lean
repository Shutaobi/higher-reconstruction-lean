import D5ActualMixedUVNormalizedYFactor
import D5ActualFirstWireRelativeAdjunctionCore
import Mathlib.Tactic.Ring

/-! Jacobian of the exact mixed reciprocal coordinates on the real
old-U chart. This is the chain-rule denominator matching the unit
in Y′=U²H, and retains the order (Y′,U) over (V,Ẑ). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]
variable (f : FirstUProduct K →+* R) (i : R)

private def mixedUV_Z_dir : OldUParam → R
  | .v => 0
  | .z => 1
  | .root _ => 0

def firstUVMixedRawZJet : FirstUProduct K →+* TrivSqZeroExt R R :=
  MvPolynomial.eval₂Hom (actualMvJet (f.comp MvPolynomial.C) mixedUV_Z_dir)
    (fun j => (f (MvPolynomial.X j),0))

theorem firstUVMixedRawZJet_Z :
    firstUVMixedRawZJet K f (MvPolynomial.C (oldUZ K)) = (f (MvPolynomial.C (oldUZ K)),1) := by
  have h : firstUVMixedRawZJet K f (MvPolynomial.C (oldUZ K)) =
      actualMvJet (f.comp MvPolynomial.C) mixedUV_Z_dir (oldUZ K) :=
    MvPolynomial.eval₂Hom_C _ _ _
  exact h.trans (actualMvJet_X (f.comp MvPolynomial.C) mixedUV_Z_dir .z)

def firstUVMixed_V_to_UZJet : FirstUProduct K →+* TrivSqZeroExt R R :=
  firstFullWireFlipRaw (R := TrivSqZeroExt R R) K (firstUVMixedRawZJet K f) ((i,0) : TrivSqZeroExt R R)
def firstUVMixed_V_to_UVJet : FirstUProduct K →+* TrivSqZeroExt R R :=
  firstFullWireFlipRaw (R := TrivSqZeroExt R R) K (actualFirstWireRawAmbientJet K f)
    ((i,-i*i) : TrivSqZeroExt R R)

theorem firstUVMixed_dU_dZ : (firstUVMixed_V_to_UZJet K f i (firstFullWireRatio K)).snd = 0 :=
  congrArg TrivSqZeroExt.snd
    (firstFullWireFlipRaw_ratio K (firstUVMixedRawZJet K f) ((i,0) : TrivSqZeroExt R R))

theorem firstUVMixed_dU_dV :
    (firstUVMixed_V_to_UVJet K f i (firstFullWireRatio K)).snd = -i * i :=
  actualFirstWire_inverse_ratio_jacobian K f i

theorem firstUVMixed_dYPrime_dZ :
    (firstUVMixed_V_to_UZJet K f i (firstVOriginalYPrimeRaw K)).snd = 1 := by
  unfold firstUVMixed_V_to_UZJet
  rw [firstUVMixed_yPrime_read, firstUVMixedRawZJet_Z, pow_two,
    TrivSqZeroExt.snd_add, actualJet_snd_mul]
  simp only [TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk, mul_zero, add_zero]

def firstUVMixedYPrimeUDet : R :=
  (firstUVMixed_V_to_UVJet K f i (firstVOriginalYPrimeRaw K)).snd *
      (firstUVMixed_V_to_UZJet K f i (firstFullWireRatio K)).snd -
    (firstUVMixed_V_to_UZJet K f i (firstVOriginalYPrimeRaw K)).snd *
      (firstUVMixed_V_to_UVJet K f i (firstFullWireRatio K)).snd

theorem firstUVMixedYPrimeUDet_sq :
    firstUVMixedYPrimeUDet K f i = i ^ 2 := by
  rw [firstUVMixedYPrimeUDet, firstUVMixed_dU_dZ, firstUVMixed_dU_dV,
    firstUVMixed_dYPrime_dZ, mul_zero, one_mul]
  ring

theorem firstUVMixedResidueCoefficients (j : R) (hi : f (firstFullWireRatio K) * i = 1) :
    -(firstUVMixedYPrimeUDet K f i) * (f (firstFullWireRatio K) ^ 2 * j) = -j := by
  rw [firstUVMixedYPrimeUDet_sq]
  calc
    _ = -((f (firstFullWireRatio K) * i) ^ 2 * j) := by ring
    _ = -j := by rw [hi, one_pow, one_mul]

#print axioms firstUVMixedRawZJet_Z
#print axioms firstUVMixed_dU_dZ
#print axioms firstUVMixed_dU_dV
#print axioms firstUVMixed_dYPrime_dZ
#print axioms firstUVMixedYPrimeUDet_sq
#print axioms firstUVMixedResidueCoefficients
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
