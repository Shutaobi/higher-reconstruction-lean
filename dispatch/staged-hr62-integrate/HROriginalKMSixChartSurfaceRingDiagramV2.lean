import HROriginalKMSecondSixPairPullbacks
import HROriginalKMSecondChartOriginalSurface

/-!
The actual ring diagram for the six verified native chart intersections
over the original affine wire contraction target.  Faithfulness on
literal Spec maps uses only the pinned Γ(Spec A) iso in Scheme,
not the missing general Γ–Spec adjunction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixChartSurfaceRingDiagram

open W4Universal UniversalResidual
open HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement
open HROriginalSecondToFirst HROriginalSecondPivotCommon HROriginalSecondSixthGlue HROriginalSecondSixPairPullbacks
open HROriginalSecondChartOriginalSurface
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem literalSpec_injective {R S : CommRingCat.{u}} {f g : R ⟶ S}
    (h : Spec.map f = Spec.map g) : f = g := by
  apply (cancel_mono (Scheme.ΓSpecIso S).inv).mp
  rw [Scheme.ΓSpecIso_inv_naturality, Scheme.ΓSpecIso_inv_naturality, h]

def originalSixChartRing : Option (Fin 5) → CommRingCat.{u}
  | none => .of (OldUPrincipal K)
  | some r => .of (EAt K r)

def originalSixChartScalar : (a : Option (Fin 5)) → CommRingCat.of (Surface K) ⟶ originalSixChartRing K a
  | none => CommRingCat.ofHom (originalSixthSurfaceScalar K)
  | some r => CommRingCat.ofHom (originalPivotSurfaceScalar K r)

def originalSixChartOpen : (a : Option (Fin 5)) → Spec (originalSixChartRing K a) ⟶ literalSixChartScheme K
  | none => literalSixChartIncl K none
  | some r => literalSixChartIncl K (some r)

def originalSixPairRing : Option (Fin 5) → Option (Fin 5) → CommRingCat.{u}
  | some i, some j => .of (SwitchedPivot K i (slotBand i j))
  | some _, none => .of (OldVDenseU K)
  | none, some _ => .of (OldVDenseU K)
  | none, none => .of (OldUPrincipal K)

def originalSixPairFstRing : (a b : Option (Fin 5)) → originalSixChartRing K a ⟶ originalSixPairRing K a b
  | some i, some j => CommRingCat.ofHom (openSwitchedPivot K i (slotBand i j))
  | some i, none => CommRingCat.ofHom
      ((sixthPivotToOldCommonEquiv K i).toRingHom.comp (sixthPivotDoubleRead K i))
  | none, some _ => CommRingCat.ofHom ((exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K))
  | none, none => 𝟙 _

def originalSixPairSndRing : (a b : Option (Fin 5)) → originalSixChartRing K b ⟶ originalSixPairRing K a b
  | some i, some j => CommRingCat.ofHom
      ((vAtlasTRing K i j).comp (openSwitchedPivot K j (slotBand j i)))
  | some _, none => CommRingCat.ofHom ((exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K))
  | none, some j => CommRingCat.ofHom
      ((sixthPivotToOldCommonEquiv K j).toRingHom.comp (sixthPivotDoubleRead K j))
  | none, none => 𝟙 _

theorem originalSixPairRing_native_pullback (a b : Option (Fin 5)) :
    IsPullback (Spec.map (originalSixPairFstRing K a b)) (Spec.map (originalSixPairSndRing K a b))
      (originalSixChartOpen K a) (originalSixChartOpen K b) := by
  cases a with
  | none =>
    cases b with
    | none =>
      simpa only [originalSixPairFstRing, originalSixPairSndRing, Spec.map_id] using literalSix_sixthSelf_pullback K
    | some j =>
      simpa only [originalSixPairFstRing, originalSixPairSndRing, originalSixChartOpen, oldVDenseUToPu, commonToPivot]
        using (literalSix_vSixth_pullback K j).flip
  | some i =>
    cases b with
    | none =>
      simpa only [originalSixPairFstRing, originalSixPairSndRing, originalSixChartOpen, oldVDenseUToPu, commonToPivot]
        using literalSix_vSixth_pullback K i
    | some j =>
      have h : Spec.map (originalSixPairSndRing K (some i) (some j)) = vAtlasT K i j ≫ vAtlasF K j i := by
        simp only [originalSixPairSndRing, vAtlasT, vAtlasF, OriginalRatioAmbient.HROriginalSecondPivotUnion.pivotOpen,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [h]
      exact literalSix_vv_pullback K i j

theorem originalSixChartRing_actual_projection (a : Option (Fin 5)) :
    Spec.map (originalSixChartScalar K a) =
      originalSixChartOpen K a ≫ literalSixChartToFirst K ≫ toOriginalHypersurface K := by
  cases a with
  | none =>
    change _ = literalSixChartIncl K none ≫ literalSixChartToFirst K ≫ toOriginalHypersurface K
    rw [← Category.assoc, literalSixChartIncl_reads]
    exact (originalSixth_reads_actual_surface K).symm
  | some r =>
    change _ = literalSixChartIncl K (some r) ≫ literalSixChartToFirst K ≫ toOriginalHypersurface K
    rw [← Category.assoc, literalSixChartIncl_reads]
    exact (originalPivot_reads_actual_surface K r).symm

theorem originalSixPairRing_same_surface (a b : Option (Fin 5)) :
    originalSixChartScalar K a ≫ originalSixPairFstRing K a b =
      originalSixChartScalar K b ≫ originalSixPairSndRing K a b := by
  apply literalSpec_injective
  rw [Spec.map_comp, Spec.map_comp, originalSixChartRing_actual_projection, originalSixChartRing_actual_projection]
  rw [← Category.assoc (Spec.map (originalSixPairFstRing K a b)), ← Category.assoc (Spec.map (originalSixPairSndRing K a b))]
  rw [(originalSixPairRing_native_pullback K a b).w]

#print axioms originalSixPairRing_native_pullback
#print axioms originalSixChartRing_actual_projection
#print axioms originalSixPairRing_same_surface

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixChartSurfaceRingDiagram
