import D5ActualFirstWireConormalTransition
import D5ActualMvPolynomialRelativeJet

/-! On the actual unquotiented first reciprocal overlap, the
ambient determinant from d(1/V) is the same negative inverse
square as the determinant of the two true conormal equations.
This is the sign/coordinate part of the relative lci adjunction,
not a claim that the adjunction theorem or properness is proved. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]

private def firstAmbientRatioIncrement : OldUParam → R
  | .v => 1
  | .z => 0
  | .root _ => 0

def actualFirstWireRawAmbientJet (f : FirstUProduct K →+* R) :
    FirstUProduct K →+* TrivSqZeroExt R R :=
  MvPolynomial.eval₂Hom (actualMvJet (f.comp MvPolynomial.C) firstAmbientRatioIncrement)
    (fun j => (f (MvPolynomial.X j),0))

theorem actualFirstWireRawAmbientJet_ratio (f : FirstUProduct K →+* R) :
    actualFirstWireRawAmbientJet K f (firstFullWireRatio K) = (f (firstFullWireRatio K),1) := by
  change actualFirstWireRawAmbientJet K f (MvPolynomial.C (oldUV K)) = _
  have eq :
      actualFirstWireRawAmbientJet K f (MvPolynomial.C (oldUV K)) =
        actualMvJet (f.comp MvPolynomial.C) firstAmbientRatioIncrement (oldUV K) :=
    MvPolynomial.eval₂Hom_C _ _ _
  exact eq.trans (actualMvJet_X (f.comp MvPolynomial.C) firstAmbientRatioIncrement .v)

theorem actualFirstWire_inverse_ratio_jet (f : FirstUProduct K →+* R) (i : R)
    (h : f (firstFullWireRatio K) * i = 1) :
    let a := actualFirstWireRawAmbientJet K f (firstFullWireRatio K)
    let b : TrivSqZeroExt R R := (i, -i * i)
    a * b = 1 := by
  let a : TrivSqZeroExt R R := (f (firstFullWireRatio K),1)
  let b : TrivSqZeroExt R R := (i,-i * i)
  have e : actualFirstWireRawAmbientJet K f (firstFullWireRatio K) = a :=
    actualFirstWireRawAmbientJet_ratio K f
  have hmul : a * b = 1 := by
    apply TrivSqZeroExt.ext
    · exact h
    · refine (actualJet_snd_mul (A := R) (x := a) (y := b)).trans ?_
      change f (firstFullWireRatio K) * (-i * i) + i * 1 = 0
      calc
        _ = -(f (firstFullWireRatio K) * i) * i + i := by ring
        _ = 0 := by rw [h]; ring
  exact (congrArg (fun w : TrivSqZeroExt R R => w * b) e).trans hmul

theorem actualFirstWire_inverse_ratio_jacobian (f : FirstUProduct K →+* R) (i : R) :
    (firstFullWireFlipRaw K (actualFirstWireRawAmbientJet K f)
      ((i,-i*i) : TrivSqZeroExt R R) (firstFullWireRatio K)).snd = (-i) * i :=
  congrArg TrivSqZeroExt.snd (firstFullWireFlipRaw_ratio K (actualFirstWireRawAmbientJet K f) _)

abbrev FirstWireRawReciprocal := Localization.Away (firstFullWireRatio K)

def firstWireRawReciprocalRead : FirstUProduct K →+* FirstWireRawReciprocal K := algebraMap _ _
def firstWireRawRatioInverse : FirstWireRawReciprocal K :=
  IsLocalization.Away.invSelf (S := FirstWireRawReciprocal K) (firstFullWireRatio K)

theorem actualFirstWire_unquotiented_adjoint_read :
    let f := firstWireRawReciprocalRead K
    let i := firstWireRawRatioInverse K
    firstFullWireFlipRaw K f i (firstVProdWireA K) = (-i) * f (firstUProdWireB K) ∧
      firstFullWireFlipRaw K f i (firstVProdWireD K) = i * f (firstUProdWireC K) ∧
      (firstFullWireFlipRaw
        (R := TrivSqZeroExt (FirstWireRawReciprocal K) (FirstWireRawReciprocal K))
        K (actualFirstWireRawAmbientJet K f)
        ((i,-i*i) : TrivSqZeroExt (FirstWireRawReciprocal K) (FirstWireRawReciprocal K))
        (firstFullWireRatio K)).snd = (-i) * i := by
  let f := firstWireRawReciprocalRead K
  let i := firstWireRawRatioInverse K
  have hi : f (firstFullWireRatio K) * i = 1 :=
    IsLocalization.Away.mul_invSelf (S := FirstWireRawReciprocal K) (firstFullWireRatio K)
  exact ⟨actualFirstWireFlip_conormal_minus K f i hi, actualFirstWireFlip_conormal_plus K f i hi,
    actualFirstWire_inverse_ratio_jacobian K f i⟩

#print axioms actualFirstWireRawAmbientJet_ratio
#print axioms actualFirstWire_inverse_ratio_jet
#print axioms actualFirstWire_inverse_ratio_jacobian
#print axioms actualFirstWire_unquotiented_adjoint_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
