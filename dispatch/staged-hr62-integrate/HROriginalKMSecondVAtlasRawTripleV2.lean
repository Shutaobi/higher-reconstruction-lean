import HROriginalKMSecondVAtlasPairs

/-!
The precise three-chart comparison on the union of the actual original
principal opens. Every arrow in the compatibility square, and every
arrow in the cyclic equation, uses the same affine ring before
applying Spec. The algebraic equalities follow from the already
verified faithful same-graph embedding, not from a postulated cocycle.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondPivotOriented
open HROriginalSecondPivotLargeSquare HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev vAtlasTriple (i j k : Fin 5) : Scheme.{u} :=
  Spec (.of (SwitchedPivot K i (tripleBand i j k)))

private theorem step_incl (i j k : Fin 5) : tripleBand j k i ⊆ tripleBand i j k :=
  fun _ ha => (tripleBand_cycle i j k ▸ ha)

def rawCycleRing (i j k : Fin 5) :
    SwitchedPivot K j (tripleBand j k i) →+* SwitchedPivot K i (tripleBand i j k) :=
  originalOrientRead K j i (tripleBand j k i) (tripleBand i j k)
    Finset.subset_union_right (step_incl i j k)

theorem rawCycleRing_dense (i j k : Fin 5) (a : SwitchedPivot K j (tripleBand j k i)) :
    localizedResidualSigma K i (tripleBand i j k) (rawCycleRing K i j k a) =
      localizedResidualSigma K j (tripleBand j k i) a :=
  originalOrientRead_dense K j i (tripleBand j k i) (tripleBand i j k)
    Finset.subset_union_right (step_incl i j k) a

def rawCycle (i j k : Fin 5) : vAtlasTriple K i j k ⟶ vAtlasTriple K j k i :=
  Spec.map (CommRingCat.ofHom (rawCycleRing K i j k))

theorem rawCycle_ring_fac (i j k : Fin 5) :
    (rawCycleRing K i j k).comp
        (replaceSlotOpen K j (slotBand j i) (tripleBand j k i) Finset.subset_union_right) =
      (replaceSlotOpen K i (slotBand i j) (tripleBand i j k) Finset.subset_union_left).comp (vAtlasTRing K i j) := by
  apply originalOrientRead_unique K
  · intro z
    change localizedResidualSigma K i (tripleBand i j k)
      (rawCycleRing K i j k (replaceSlotOpen K j (slotBand j i) (tripleBand j k i)
        Finset.subset_union_right z)) = _
    rw [rawCycleRing_dense]
    exact DFunLike.congr_fun (pivotRestriction_dense K j (slotBand j i) (tripleBand j k i) Finset.subset_union_right) z
  · intro z
    change localizedResidualSigma K i (tripleBand i j k)
      (replaceSlotOpen K i (slotBand i j) (tripleBand i j k) Finset.subset_union_left
        (vAtlasTRing K i j z)) = _
    have e := DFunLike.congr_fun (pivotRestriction_dense K i (slotBand i j)
      (tripleBand i j k) Finset.subset_union_left) (vAtlasTRing K i j z)
    exact e.trans (vAtlasTRing_dense K i j z)

theorem rawCycle_fac (i j k : Fin 5) :
    rawCycle K i j k ≫ restrictArrow K j (slotBand j i) (tripleBand j k i) Finset.subset_union_right =
      restrictArrow K i (slotBand i j) (tripleBand i j k) Finset.subset_union_left ≫ vAtlasT K i j := by
  simp only [rawCycle, vAtlasT, restrictArrow, ← Spec.map_comp, ← CommRingCat.ofHom_comp, rawCycle_ring_fac]

theorem rawCycle_ring_cocycle (i j k : Fin 5) :
    (rawCycleRing K i j k).comp ((rawCycleRing K j k i).comp (rawCycleRing K k i j)) =
      RingHom.id (SwitchedPivot K i (tripleBand i j k)) := by
  apply originalOrientRead_unique K
  · intro z
    change localizedResidualSigma K i (tripleBand i j k)
      (rawCycleRing K i j k (rawCycleRing K j k i (rawCycleRing K k i j z))) =
        localizedResidualSigma K i (tripleBand i j k) z
    rw [rawCycleRing_dense, rawCycleRing_dense, rawCycleRing_dense]
  · intro z
    rfl

theorem rawCycle_cocycle (i j k : Fin 5) :
    rawCycle K i j k ≫ rawCycle K j k i ≫ rawCycle K k i j = 𝟙 _ := by
  simp only [rawCycle, ← Spec.map_comp, ← CommRingCat.ofHom_comp, rawCycle_ring_cocycle,
    CommRingCat.ofHom_id, Spec.map_id]

#print axioms rawCycleRing_dense
#print axioms rawCycle_ring_fac
#print axioms rawCycle_fac
#print axioms rawCycle_ring_cocycle
#print axioms rawCycle_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
