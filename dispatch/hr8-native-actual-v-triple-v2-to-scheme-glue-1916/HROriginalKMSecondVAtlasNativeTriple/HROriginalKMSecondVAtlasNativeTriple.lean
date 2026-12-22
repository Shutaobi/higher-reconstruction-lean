import HROriginalKMSecondVAtlasRawTriple
import Mathlib.AlgebraicGeometry.Gluing

/-!
Transport the actual raw cyclic comparison along the two verified
native pullback projections. This is the literal `t'` of the original
five-frame gluing: no arbitrary transition or cocycle is an input.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasNativeTriple

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondVAtlasPairs HROriginalSecondVAtlasRawTriple
universe u
variable (K : Type u) [Field K]

attribute [local instance] vAtlasF_open

theorem nativeVTriple_isPullback (i j k : Fin 5) :
    IsPullback
      (restrictArrow K i (slotBand i j) (tripleBand i j k) Finset.subset_union_left)
      (restrictArrow K i (slotBand i k) (tripleBand i j k) Finset.subset_union_right)
      (vAtlasF K i j) (vAtlasF K i k) :=
  actual_pivot_union_pullback K i (slotBand i j) (slotBand i k)

def nativeVTripleIso (i j k : Fin 5) :
    vAtlasTriple K i j k ≅ pullback (vAtlasF K i j) (vAtlasF K i k) :=
  (nativeVTriple_isPullback K i j k).isoPullback

theorem nativeVTripleIso_fst (i j k : Fin 5) :
    (nativeVTripleIso K i j k).hom ≫ pullback.fst (vAtlasF K i j) (vAtlasF K i k) =
      restrictArrow K i (slotBand i j) (tripleBand i j k) Finset.subset_union_left :=
  (nativeVTriple_isPullback K i j k).isoPullback_hom_fst

theorem nativeVTripleIso_snd (i j k : Fin 5) :
    (nativeVTripleIso K i j k).hom ≫ pullback.snd (vAtlasF K i j) (vAtlasF K i k) =
      restrictArrow K i (slotBand i k) (tripleBand i j k) Finset.subset_union_right :=
  (nativeVTriple_isPullback K i j k).isoPullback_hom_snd

variable [CharZero K]

def nativeVTripleTransition (i j k : Fin 5) :
    pullback (vAtlasF K i j) (vAtlasF K i k) ⟶ pullback (vAtlasF K j k) (vAtlasF K j i) :=
  (nativeVTripleIso K i j k).inv ≫ rawCycle K i j k ≫ (nativeVTripleIso K j k i).hom

theorem nativeVTripleTransition_fac (i j k : Fin 5) :
    nativeVTripleTransition K i j k ≫ pullback.snd (vAtlasF K j k) (vAtlasF K j i) =
      pullback.fst (vAtlasF K i j) (vAtlasF K i k) ≫ vAtlasT K i j := by
  calc
    _ = (nativeVTripleIso K i j k).inv ≫ rawCycle K i j k ≫
          restrictArrow K j (slotBand j i) (tripleBand j k i) Finset.subset_union_right := by
      simp only [nativeVTripleTransition, Category.assoc, nativeVTripleIso_snd]
    _ = (nativeVTripleIso K i j k).inv ≫
          restrictArrow K i (slotBand i j) (tripleBand i j k) Finset.subset_union_left ≫ vAtlasT K i j :=
      congrArg (fun f => (nativeVTripleIso K i j k).inv ≫ f) (rawCycle_fac K i j k)
    _ = _ := by
      rw [← nativeVTripleIso_fst K i j k]
      simp

theorem nativeVTripleTransition_cocycle (i j k : Fin 5) :
    nativeVTripleTransition K i j k ≫ nativeVTripleTransition K j k i ≫
      nativeVTripleTransition K k i j = 𝟙 _ := by
  calc
    _ = (nativeVTripleIso K i j k).inv ≫
        (rawCycle K i j k ≫ rawCycle K j k i ≫ rawCycle K k i j) ≫
        (nativeVTripleIso K i j k).hom := by
      simp only [nativeVTripleTransition, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [rawCycle_cocycle]; simp

#print axioms nativeVTriple_isPullback
#print axioms nativeVTripleIso_fst
#print axioms nativeVTripleIso_snd
#print axioms nativeVTripleTransition_fac
#print axioms nativeVTripleTransition_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasNativeTriple
