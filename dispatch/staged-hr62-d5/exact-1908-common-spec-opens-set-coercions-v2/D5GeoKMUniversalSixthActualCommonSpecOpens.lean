import D5GeoKMUniversalSixthActualFivePivotIntersections
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Scheme-level principal opens on the actual sixth and five v-side
universal affine models, with the same verified reciprocal rings. This
does not identify the colimit with the paper's original resolution or
descend the perverse tilting object. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual AlgebraicGeometry CategoryTheory
universe u
variable (K : Type u) [Field K] [CharZero K]

def universalSixthCommonToSixth : Spec (.of (OldUPrincipalV K)) ⟶ Spec (.of (OldUPrincipal K)) :=
  Spec.map (CommRingCat.ofHom (oldUPrincipalVRead K))

omit [CharZero K] in
theorem universalSixthCommonToSixth_isOpenImmersion :
    IsOpenImmersion (universalSixthCommonToSixth K) :=
  IsOpenImmersion.of_isLocalization (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))

omit [CharZero K] in
theorem universalSixthCommonToSixth_range :
    Set.range (universalSixthCommonToSixth K).base =
      (↑(PrimeSpectrum.basicOpen (oldUBaseToPu K (oldUV K))) : Set (PrimeSpectrum (OldUPrincipal K))) :=
  PrimeSpectrum.localization_away_comap_range (OldUPrincipalV K) (oldUBaseToPu K (oldUV K))

def universalSixthCommonIsoPivot (r : Fin 5) :
    Spec (.of (OldUPrincipalV K)) ≅ Spec (.of (SixthPivotDoubleOpen K r)) := by
  let e := sixthPivotToSixthCommonEquiv K r
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  exact asIso (Spec.map (CommRingCat.ofHom e.toRingHom))

def universalSixthPivotOpenArrow (r : Fin 5) :
    Spec (.of (SixthPivotDoubleOpen K r)) ⟶ Spec (.of (EAt K r)) :=
  Spec.map (CommRingCat.ofHom (sixthPivotDoubleRead K r))

omit [CharZero K] in
theorem universalSixthPivotOpenArrow_isOpenImmersion (r : Fin 5) :
    IsOpenImmersion (universalSixthPivotOpenArrow K r) := by
  letI := sixthPivotDouble_isLocalization K r
  exact IsOpenImmersion.of_isLocalization (S := SixthPivotDoubleOpen K r) (sixthPivotDenominator K r)

omit [CharZero K] in
theorem universalSixthPivotOpenArrow_range (r : Fin 5) :
    Set.range (universalSixthPivotOpenArrow K r).base =
      (↑(PrimeSpectrum.basicOpen (sixthPivotDenominator K r)) : Set (PrimeSpectrum (EAt K r))) := by
  letI := sixthPivotDouble_isLocalization K r
  exact PrimeSpectrum.localization_away_comap_range (SixthPivotDoubleOpen K r) (sixthPivotDenominator K r)

def universalSixthCommonToPivot (r : Fin 5) :
    Spec (.of (OldUPrincipalV K)) ⟶ Spec (.of (EAt K r)) :=
  (universalSixthCommonIsoPivot K r).hom ≫ universalSixthPivotOpenArrow K r

theorem universalSixthCommonToPivot_isOpenImmersion (r : Fin 5) :
    IsOpenImmersion (universalSixthCommonToPivot K r) := by
  letI := universalSixthPivotOpenArrow_isOpenImmersion K r
  unfold universalSixthCommonToPivot
  infer_instance

#print axioms universalSixthCommonToSixth_isOpenImmersion
#print axioms universalSixthCommonToSixth_range
#print axioms universalSixthCommonIsoPivot
#print axioms universalSixthPivotOpenArrow_isOpenImmersion
#print axioms universalSixthPivotOpenArrow_range
#print axioms universalSixthCommonToPivot_isOpenImmersion

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
