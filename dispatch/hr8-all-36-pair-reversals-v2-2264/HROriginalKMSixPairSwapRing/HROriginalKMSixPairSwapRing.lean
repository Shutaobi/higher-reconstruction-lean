import HROriginalKMSixChartSurfaceRingDiagram

/-! Reverse each of the actual 36 pair rings by its existing original
coordinate transition.  The mixed pair is literally the same old
common, while the v-v case is its already proved dense-ring map. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixPairSwapRing

open W4Universal UniversalResidual OriginalRatioAmbient
open HROriginalKMSixChartSurfaceRingDiagram HROriginalWireBase
open OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalSixPairSwapRing :
    (a b : Option (Fin 5)) → originalSixPairRing K b a ⟶ originalSixPairRing K a b
  | some i, some j => CommRingCat.ofHom (vAtlasTRing K i j)
  | some _, none => 𝟙 _
  | none, some _ => 𝟙 _
  | none, none => 𝟙 _

theorem originalSixPairSwapRing_reads_snd (a b : Option (Fin 5)) :
    originalSixPairFstRing K b a ≫ originalSixPairSwapRing K a b = originalSixPairSndRing K a b := by
  cases a with
  | none => cases b <;> simp only [originalSixPairSwapRing, Category.comp_id, originalSixPairFstRing, originalSixPairSndRing]
  | some i =>
    cases b with
    | none => simp only [originalSixPairSwapRing, Category.comp_id, originalSixPairFstRing, originalSixPairSndRing]
    | some j => simp only [originalSixPairSwapRing, originalSixPairFstRing, originalSixPairSndRing, CommRingCat.ofHom_comp]

theorem originalSixPairSwapRing_involution (a b : Option (Fin 5)) :
    originalSixPairSwapRing K a b ≫ originalSixPairSwapRing K b a = 𝟙 _ := by
  cases a with
  | none => cases b <;> simp only [originalSixPairSwapRing, Category.comp_id]
  | some i =>
    cases b with
    | none => simp only [originalSixPairSwapRing, Category.comp_id]
    | some j =>
      have h : (vAtlasTRing K j i).comp (vAtlasTRing K i j) =
          RingHom.id (SwitchedPivot K j (slotBand j i)) := by
        apply RingHom.ext
        intro x
        apply localizedResidualSigma_injective K j (slotBand j i)
        change localizedResidualSigma K j (slotBand j i) (vAtlasTRing K j i (vAtlasTRing K i j x)) =
          localizedResidualSigma K j (slotBand j i) x
        rw [vAtlasTRing_dense, vAtlasTRing_dense]
      simp only [originalSixPairSwapRing, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_id]
      rfl

theorem originalSixPairSwapRing_reads_fst (a b : Option (Fin 5)) :
    originalSixPairSndRing K b a ≫ originalSixPairSwapRing K a b = originalSixPairFstRing K a b := by
  rw [← originalSixPairSwapRing_reads_snd K b a, Category.assoc, originalSixPairSwapRing_involution K b a,
    Category.comp_id]

theorem originalSixPairSwapRing_over_surface (a b : Option (Fin 5)) :
    (originalSixChartScalar K b ≫ originalSixPairFstRing K b a) ≫ originalSixPairSwapRing K a b =
      originalSixChartScalar K a ≫ originalSixPairFstRing K a b := by
  rw [Category.assoc, originalSixPairSwapRing_reads_snd, originalSixPairRing_same_surface K a b]

#print axioms originalSixPairSwapRing_reads_snd
#print axioms originalSixPairSwapRing_involution
#print axioms originalSixPairSwapRing_reads_fst
#print axioms originalSixPairSwapRing_over_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixPairSwapRing
