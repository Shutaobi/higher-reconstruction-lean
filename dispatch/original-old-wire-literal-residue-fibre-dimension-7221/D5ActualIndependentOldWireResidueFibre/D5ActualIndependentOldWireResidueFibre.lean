import D5ActualIndependentOldWireFieldCover
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! The literal residue point of the original pre-arc Wire and its
Cartesian fibre. Characteristic zero is inherited via the actual
ground field morphism; no arbitrary F-point is substituted. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalKMIndependentOldRawAtlas
universe u
variable {K : Type u} [Field K]

abbrev OriginalOldWireResidueField (x : PrimeSpectrum (HROriginalWireBase.Surface K)) : Type u :=
  x.asIdeal.ResidueField

abbrev originalOldWireResidueRead (x : PrimeSpectrum (HROriginalWireBase.Surface K)) :
    HROriginalWireBase.Surface K →+* OriginalOldWireResidueField x :=
  algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireResidueField x)

theorem originalOldWireResidueRead_ker (x : PrimeSpectrum (HROriginalWireBase.Surface K)) :
    RingHom.ker (originalOldWireResidueRead x) = x.asIdeal :=
  Ideal.ker_algebraMap_residueField x.asIdeal

theorem originalOldWireResidueRead_hits (x : PrimeSpectrum (HROriginalWireBase.Surface K))
    (y : PrimeSpectrum (OriginalOldWireResidueField x)) :
    (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x))).base y = x := by
  have hy : y.asIdeal = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right y.isPrime.ne_top
  apply PrimeSpectrum.ext
  change Ideal.comap (originalOldWireResidueRead x) y.asIdeal = x.asIdeal
  rw [hy, ← RingHom.ker_eq_comap_bot]
  exact originalOldWireResidueRead_ker x

theorem originalOldWireResidueField_charZero [CharZero K]
    (x : PrimeSpectrum (HROriginalWireBase.Surface K)) :
    CharZero (OriginalOldWireResidueField x) := by
  let g : K →+* OriginalOldWireResidueField x :=
    (originalOldWireResidueRead x).comp ((originalBToSurface K).comp MvPolynomial.C)
  refine ⟨fun m n h => Nat.cast_injective (R := K) (g.injective ?_)⟩
  simpa only [map_natCast] using h

variable (K) [CharZero K] (x : PrimeSpectrum (HROriginalWireBase.Surface K))

abbrev independentOldWireResidueFibre : Scheme.{u} :=
  independentOldWireFieldFibre K (originalOldWireResidueRead x)

theorem independentOldWireResidueFibre_isPullback :
    IsPullback (independentOldWireFieldFibre_toOld K (originalOldWireResidueRead x))
      (independentOldWireFieldFibre_toField K (originalOldWireResidueRead x))
      (independentOldRawWireProjection K) (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x))) :=
  independentOldWireFieldFibre_isPullback K (originalOldWireResidueRead x)

#print axioms originalOldWireResidueRead_hits
#print axioms originalOldWireResidueField_charZero
#print axioms independentOldWireResidueFibre_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
