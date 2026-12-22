import D5GeoKMOriginalResidualAmbientPivotLocalization
import HROriginalKMOpenIntersection

/-!
# Actual middle-pivot triple restriction in the original second atlas

The actual projective ratio chart cuts for two slot sets J,L meet in the
open obtained by inverting their union, inside the same normalized pivot.
This identifies a native Scheme pullback with that specific original ring.
It supplies the middle-chart intersection needed by an ordered triple,
not the separate marked transport between different pivots.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotUnion

open UniversalResidual

universe u

noncomputable section

variable (K : Type u) [Field K]
variable (r : Fin 5)

theorem pivot_principal_open_reads_slots (J : Finset (Fin 4)) (x : PrimeSpectrum (EAt K r)) :
    x ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K r J) ↔
      ∀ j ∈ J, x ∈ PrimeSpectrum.basicOpen (projectiveValueAt K r j) := by
  have hd : pivotSwitchDenominator K r J = ∏ j ∈ J, projectiveValueAt K r j := by
    simp only [pivotSwitchDenominator, switchDenominator, map_prod, ambientResidualRead_X]
  rw [hd]
  clear hd
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (x ∈ PrimeSpectrum.basicOpen (projectiveValueAt K r j) ∧
      x ∈ PrimeSpectrum.basicOpen (∏ k ∈ J, projectiveValueAt K r k)) ↔ _
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact h₁
      · exact ih.mp h₂ k h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _),
        ih.mpr (fun k hk => h k (Finset.mem_insert_of_mem hk))⟩

private theorem unit_in_larger_open (J L : Finset (Fin 4)) (h : J ⊆ L) :
    IsUnit (algebraMap (EAt K r) (SwitchedPivot K r L) (pivotSwitchDenominator K r J)) := by
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
    (f := pivotSwitchDenominator K r L) (g := pivotSwitchDenominator K r J)).mp
  intro x hx
  exact (pivot_principal_open_reads_slots K r J x).mpr
    (fun j hj => (pivot_principal_open_reads_slots K r L x).mp hx j (h hj))

def replaceSlotOpen (J L : Finset (Fin 4)) (h : J ⊆ L) :
    SwitchedPivot K r J →+* SwitchedPivot K r L :=
  IsLocalization.Away.lift (S := SwitchedPivot K r J) (g := algebraMap (EAt K r) (SwitchedPivot K r L))
    (pivotSwitchDenominator K r J) (unit_in_larger_open K r J L h)

theorem replaceSlotOpen_read (J L : Finset (Fin 4)) (h : J ⊆ L) (a : EAt K r) :
    replaceSlotOpen K r J L h (openSwitchedPivot K r J a) = openSwitchedPivot K r L a :=
  IsLocalization.Away.lift_eq _ _ _

def pivotOpen (J : Finset (Fin 4)) : Spec (.of (SwitchedPivot K r J)) ⟶ Spec (.of (EAt K r)) :=
  Spec.map (CommRingCat.ofHom (openSwitchedPivot K r J))

private instance (J : Finset (Fin 4)) : IsOpenImmersion (pivotOpen K r J) :=
  IsOpenImmersion.of_isLocalization (S := SwitchedPivot K r J) (pivotSwitchDenominator K r J)

def restrictArrow (J L : Finset (Fin 4)) (h : J ⊆ L) :
    Spec (.of (SwitchedPivot K r L)) ⟶ Spec (.of (SwitchedPivot K r J)) :=
  Spec.map (CommRingCat.ofHom (replaceSlotOpen K r J L h))

theorem restrictArrow_over (J L : Finset (Fin 4)) (h : J ⊆ L) :
    restrictArrow K r J L h ≫ pivotOpen K r J = pivotOpen K r L := by
  have hr : (replaceSlotOpen K r J L h).comp (openSwitchedPivot K r J) =
      openSwitchedPivot K r L := RingHom.ext (replaceSlotOpen_read K r J L h)
  simp only [restrictArrow, pivotOpen, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]

private theorem pivotOpen_range (J : Finset (Fin 4)) :
    Set.range (pivotOpen K r J).base =
      (↑(PrimeSpectrum.basicOpen (pivotSwitchDenominator K r J)) : Set (PrimeSpectrum (EAt K r))) :=
  PrimeSpectrum.localization_away_comap_range (SwitchedPivot K r J) (pivotSwitchDenominator K r J)

theorem pivotOpen_union_intersection (J L : Finset (Fin 4)) :
    Set.range (pivotOpen K r (J ∪ L)).base =
      Set.range (pivotOpen K r J).base ∩ Set.range (pivotOpen K r L).base := by
  rw [pivotOpen_range, pivotOpen_range, pivotOpen_range]
  ext x
  change x ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K r (J ∪ L)) ↔
    x ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K r J) ∧
      x ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K r L)
  rw [pivot_principal_open_reads_slots, pivot_principal_open_reads_slots, pivot_principal_open_reads_slots]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_union.mpr (Or.inl hj)),
      fun j hj => h j (Finset.mem_union.mpr (Or.inr hj))⟩
  · rintro ⟨hJ, hL⟩ j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hJ j hj
    · exact hL j hj

theorem actual_pivot_union_pullback (J L : Finset (Fin 4)) :
    IsPullback (restrictArrow K r J (J ∪ L) Finset.subset_union_left)
      (restrictArrow K r L (J ∪ L) Finset.subset_union_right) (pivotOpen K r J) (pivotOpen K r L) := by
  have hJ := restrictArrow_over K r J (J ∪ L) Finset.subset_union_left
  have hL := restrictArrow_over K r L (J ∪ L) Finset.subset_union_right
  letI : IsOpenImmersion (restrictArrow K r J (J ∪ L) Finset.subset_union_left ≫ pivotOpen K r J) := by
    rw [hJ]
    infer_instance
  refine Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range _ _ _ _
    (hJ.trans hL.symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range ((restrictArrow K r J (J ∪ L) Finset.subset_union_left) ≫ pivotOpen K r J).base =
    Set.range (pivotOpen K r J).base ∩ Set.range (pivotOpen K r L).base
  rw [hJ]
  exact pivotOpen_union_intersection K r J L

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotUnion

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotUnion

#print axioms replaceSlotOpen_read
#print axioms restrictArrow_over
#print axioms pivotOpen_union_intersection
#print axioms actual_pivot_union_pullback
