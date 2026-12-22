import D5GeoKMUniversalOriginalVFrameActualPivotOverlap
import Mathlib.AlgebraicGeometry.Gluing

/-!
For each of the sixteen actual original v standard frames the five
named pivot principal opens are a genuine native open cover. Each
open is identified with the correct principal open of its named
pivot, preserving the literal old-v structure morphism.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

abbrev originalVFrameScheme : Scheme.{u} := Spec (.of (ActualOriginalVFrameCut K frame))
abbrev originalVFramePatch (i : Fin 5) : Scheme.{u} := Spec (.of (ActualOriginalVFramePivotOpen K frame i))

def originalVFramePatchIncl (i : Fin 5) : originalVFramePatch K frame i ⟶ originalVFrameScheme K frame :=
  Spec.map (CommRingCat.ofHom (actualOriginalVFramePivotOpenRead K frame i))

omit [CharZero K] in
theorem originalVFramePatch_open (i : Fin 5) : IsOpenImmersion (originalVFramePatchIncl K frame i) := by
  letI := actualOriginalVFramePivotOpen_isLocalization K frame i
  exact IsOpenImmersion.of_isLocalization (S := ActualOriginalVFramePivotOpen K frame i)
    (actualOriginalVFramePivotDenominator K frame i)

omit [CharZero K] in
theorem originalVFramePatch_range (i : Fin 5) :
    Set.range (originalVFramePatchIncl K frame i).base =
      (↑(PrimeSpectrum.basicOpen (actualOriginalVFramePivotDenominator K frame i)) :
        Set (PrimeSpectrum (ActualOriginalVFrameCut K frame))) := by
  letI := actualOriginalVFramePivotOpen_isLocalization K frame i
  exact PrimeSpectrum.localization_away_comap_range (ActualOriginalVFramePivotOpen K frame i)
    (actualOriginalVFramePivotDenominator K frame i)

theorem originalVFramePatch_covers (x : originalVFrameScheme K frame) :
    ∃ (i : Fin 5) (y : originalVFramePatch K frame i), (originalVFramePatchIncl K frame i).base y = x := by
  obtain ⟨i, hi⟩ := actualOriginalVFrame_pivot_prime_cover K frame x
  have hx : x ∈ Set.range (originalVFramePatchIncl K frame i).base := by
    rw [originalVFramePatch_range]
    exact hi
  obtain ⟨y, hy⟩ := hx
  exact ⟨i, y, hy⟩

def originalVFrameCover : Scheme.OpenCover (originalVFrameScheme K frame) :=
  Scheme.Cover.mkOfCovers (Fin 5) (originalVFramePatch K frame) (originalVFramePatchIncl K frame)
    (originalVFramePatch_covers K frame) (originalVFramePatch_open K frame)

def originalVFramePatchIsoPivot (i : Fin 5) :
    originalVFramePatch K frame i ≅ Spec (.of (SwitchedPivot K i (actualOriginalVChangingSlots frame i))) where
  hom := Spec.map (actualOriginalVFramePivotTransition K frame i).toCommRingCatIso.inv
  inv := Spec.map (actualOriginalVFramePivotTransition K frame i).toCommRingCatIso.hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def originalVFramePatchToPivot (i : Fin 5) :
    originalVFramePatch K frame i ⟶ Spec (.of (EAt K i)) :=
  (originalVFramePatchIsoPivot K frame i).hom ≫
    Spec.map (CommRingCat.ofHom (openSwitchedPivot K i (actualOriginalVChangingSlots frame i)))

theorem originalVFramePatchToPivot_open (i : Fin 5) :
    IsOpenImmersion (originalVFramePatchToPivot K frame i) := by
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (openSwitchedPivot K i (actualOriginalVChangingSlots frame i)))) :=
    IsOpenImmersion.of_isLocalization (S := SwitchedPivot K i (actualOriginalVChangingSlots frame i))
      (pivotSwitchDenominator K i (actualOriginalVChangingSlots frame i))
  unfold originalVFramePatchToPivot
  infer_instance

#print axioms originalVFramePatch_open
#print axioms originalVFramePatch_range
#print axioms originalVFramePatch_covers
#print axioms originalVFrameCover
#print axioms originalVFramePatchToPivot_open

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover
