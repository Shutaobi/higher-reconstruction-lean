import HROriginalKMSecondOriginalVFrameCover
import HROriginalKMOpenIntersection

/-!
On an arbitrary original standard v-frame the native intersection of
its two named pivot opens inverts the union of their actual changed
ratio slots. The maps are the original localization restrictions,
which will be compared with the actual graph cocycle in a separate
module.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameUnion

open W4Universal UniversalResidual HROriginalSecondOriginalVFrameCover
universe u
variable (K : Type u) [Field K]
variable (frame : Fin 4 → Bool)

def originalFrameSlotDenominator (J : Finset (Fin 4)) : ActualOriginalVFrameCut K frame :=
  ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (switchDenominator K J)

abbrev OriginalFrameSlotOpen (J : Finset (Fin 4)) :=
  Localization.Away (originalFrameSlotDenominator K frame J)

def originalFrameSlotRing (J : Finset (Fin 4)) :
    ActualOriginalVFrameCut K frame →+* OriginalFrameSlotOpen K frame J := algebraMap _ _

theorem originalFrameSlotOpen_primes (J : Finset (Fin 4))
    (x : PrimeSpectrum (ActualOriginalVFrameCut K frame)) :
    x ∈ PrimeSpectrum.basicOpen (originalFrameSlotDenominator K frame J) ↔
      ∀ j ∈ J, x ∈ PrimeSpectrum.basicOpen
        (ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (MvPolynomial.X j)) := by
  have h : originalFrameSlotDenominator K frame J =
    ∏ j ∈ J, ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (MvPolynomial.X j) := by
    simp only [originalFrameSlotDenominator, switchDenominator, map_prod]
  rw [h]
  clear h
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (x ∈ PrimeSpectrum.basicOpen
      (ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (MvPolynomial.X j)) ∧
      x ∈ PrimeSpectrum.basicOpen (∏ k ∈ J,
        ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (MvPolynomial.X k))) ↔ _
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact h₁
      · exact ih.mp h₂ k h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _),
        ih.mpr (fun k hk => h k (Finset.mem_insert_of_mem hk))⟩

private theorem originalFrameSlot_open_in_larger (J L : Finset (Fin 4)) (h : J ⊆ L) :
    IsUnit (originalFrameSlotRing K frame L (originalFrameSlotDenominator K frame J)) := by
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
    (f := originalFrameSlotDenominator K frame L) (g := originalFrameSlotDenominator K frame J)).mp
  intro x hx
  exact (originalFrameSlotOpen_primes K frame J x).mpr
    (fun j hj => (originalFrameSlotOpen_primes K frame L x).mp hx j (h hj))

def originalFrameSlotRestrict (J L : Finset (Fin 4)) (h : J ⊆ L) :
    OriginalFrameSlotOpen K frame J →+* OriginalFrameSlotOpen K frame L :=
  IsLocalization.Away.lift (S := OriginalFrameSlotOpen K frame J) (g := originalFrameSlotRing K frame L)
    (originalFrameSlotDenominator K frame J) (originalFrameSlot_open_in_larger K frame J L h)

theorem originalFrameSlotRestrict_read (J L : Finset (Fin 4)) (h : J ⊆ L) (a : ActualOriginalVFrameCut K frame) :
    originalFrameSlotRestrict K frame J L h (originalFrameSlotRing K frame J a) =
      originalFrameSlotRing K frame L a :=
  IsLocalization.Away.lift_eq (S := OriginalFrameSlotOpen K frame J) (g := originalFrameSlotRing K frame L)
    (originalFrameSlotDenominator K frame J) (originalFrameSlot_open_in_larger K frame J L h) a

def originalFrameSlotIncl (J : Finset (Fin 4)) :
    Spec (.of (OriginalFrameSlotOpen K frame J)) ⟶ originalVFrameScheme K frame :=
  Spec.map (CommRingCat.ofHom (originalFrameSlotRing K frame J))

private instance (J : Finset (Fin 4)) : IsOpenImmersion (originalFrameSlotIncl K frame J) :=
  IsOpenImmersion.of_isLocalization (S := OriginalFrameSlotOpen K frame J) (originalFrameSlotDenominator K frame J)

def originalFrameSlotMap (J L : Finset (Fin 4)) (h : J ⊆ L) :
    Spec (.of (OriginalFrameSlotOpen K frame L)) ⟶ Spec (.of (OriginalFrameSlotOpen K frame J)) :=
  Spec.map (CommRingCat.ofHom (originalFrameSlotRestrict K frame J L h))

theorem originalFrameSlotMap_reads (J L : Finset (Fin 4)) (h : J ⊆ L) :
    originalFrameSlotMap K frame J L h ≫ originalFrameSlotIncl K frame J =
      originalFrameSlotIncl K frame L := by
  have hh : (originalFrameSlotRestrict K frame J L h).comp (originalFrameSlotRing K frame J) =
      originalFrameSlotRing K frame L := RingHom.ext (originalFrameSlotRestrict_read K frame J L h)
  simp only [originalFrameSlotMap, originalFrameSlotIncl, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hh]

private theorem originalFrameSlot_range (J : Finset (Fin 4)) :
    Set.range (originalFrameSlotIncl K frame J).base =
      (↑(PrimeSpectrum.basicOpen (originalFrameSlotDenominator K frame J)) :
        Set (PrimeSpectrum (ActualOriginalVFrameCut K frame))) :=
  PrimeSpectrum.localization_away_comap_range (OriginalFrameSlotOpen K frame J)
    (originalFrameSlotDenominator K frame J)

theorem originalFrameSlot_union_range (J L : Finset (Fin 4)) :
    Set.range (originalFrameSlotIncl K frame (J ∪ L)).base =
      Set.range (originalFrameSlotIncl K frame J).base ∩ Set.range (originalFrameSlotIncl K frame L).base := by
  rw [originalFrameSlot_range, originalFrameSlot_range, originalFrameSlot_range]
  ext x
  change x ∈ PrimeSpectrum.basicOpen (originalFrameSlotDenominator K frame (J ∪ L)) ↔
    x ∈ PrimeSpectrum.basicOpen (originalFrameSlotDenominator K frame J) ∧
      x ∈ PrimeSpectrum.basicOpen (originalFrameSlotDenominator K frame L)
  rw [originalFrameSlotOpen_primes, originalFrameSlotOpen_primes, originalFrameSlotOpen_primes]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_union.mpr (Or.inl hj)),
      fun j hj => h j (Finset.mem_union.mpr (Or.inr hj))⟩
  · rintro ⟨hJ, hL⟩ j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hJ j hj
    · exact hL j hj

theorem originalFrameSlot_union_pullback (J L : Finset (Fin 4)) :
    IsPullback (originalFrameSlotMap K frame J (J ∪ L) Finset.subset_union_left)
      (originalFrameSlotMap K frame L (J ∪ L) Finset.subset_union_right)
      (originalFrameSlotIncl K frame J) (originalFrameSlotIncl K frame L) := by
  have hJ := originalFrameSlotMap_reads K frame J (J ∪ L) Finset.subset_union_left
  have hL := originalFrameSlotMap_reads K frame L (J ∪ L) Finset.subset_union_right
  letI : IsOpenImmersion (originalFrameSlotMap K frame J (J ∪ L) Finset.subset_union_left ≫
      originalFrameSlotIncl K frame J) := by rw [hJ]; infer_instance
  refine Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range _ _ _ _ (hJ.trans hL.symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range ((originalFrameSlotMap K frame J (J ∪ L) Finset.subset_union_left) ≫
      originalFrameSlotIncl K frame J).base =
    Set.range (originalFrameSlotIncl K frame J).base ∩ Set.range (originalFrameSlotIncl K frame L).base
  rw [hJ]
  exact originalFrameSlot_union_range K frame J L

theorem originalFramePatch_pair_pullback (i j : Fin 5) :
    IsPullback
      (originalFrameSlotMap K frame (actualOriginalVChangingSlots frame i)
        (actualOriginalVChangingSlots frame i ∪ actualOriginalVChangingSlots frame j) Finset.subset_union_left)
      (originalFrameSlotMap K frame (actualOriginalVChangingSlots frame j)
        (actualOriginalVChangingSlots frame i ∪ actualOriginalVChangingSlots frame j) Finset.subset_union_right)
      (originalVFramePatchIncl K frame i) (originalVFramePatchIncl K frame j) :=
  originalFrameSlot_union_pullback K frame (actualOriginalVChangingSlots frame i)
    (actualOriginalVChangingSlots frame j)

#print axioms originalFrameSlotOpen_primes
#print axioms originalFrameSlotRestrict_read
#print axioms originalFrameSlotMap_reads
#print axioms originalFrameSlot_union_range
#print axioms originalFrameSlot_union_pullback
#print axioms originalFramePatch_pair_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameUnion
