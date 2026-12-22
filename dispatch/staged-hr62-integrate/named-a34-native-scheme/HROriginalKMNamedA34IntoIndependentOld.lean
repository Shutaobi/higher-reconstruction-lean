import HROriginalKMNamedA34AtlasArrows
import HROriginalKMIndependentOldRawIsoOverWire

/-! The original specialized A₃/A₄ opens meet along the *existing*
named six-atlas gluing arrows after mapping to the independent old raw
scheme. The independent scheme is 32-chart graph closure, not a
second name for the six charts. These results alone do not say that
the specialized source charts are completed pullback opens. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34IntoIndependentOld

open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens
open OriginalRatioAmbient.HROriginalKMNamedA34SpecSpecialization
open OriginalRatioAmbient.HROriginalKMNamedA34AtlasArrows
open OriginalRatioAmbient.HROriginalSecondVAtlasPairs OriginalRatioAmbient.HROriginalSecondPivotUnion
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMIndependentOldRawAtlas
open HROriginalSecondSixthGlue HROriginalKMNamedSixFaithfulTarget
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def namedA34ThirdIntoIndependentOld : namedA34ThirdChart c i ⟶ independentOldRawScheme K :=
  namedA34ChartThirdSpecialization c i ≫
    originalSixChartOpen K (some (2 : Fin 5)) ≫ (nativeToIndependentOldRawIso K).hom

def namedA34FourthIntoIndependentOld : namedA34FourthChart c i ⟶ independentOldRawScheme K :=
  namedA34ChartFourthSpecialization c i ≫
    originalSixChartOpen K (some (3 : Fin 5)) ≫ (nativeToIndependentOldRawIso K).hom

theorem namedA34ThirdIndependentOld_glues :
    namedA34ThirdLeg c i ≫ namedA34ThirdIntoIndependentOld c i =
      (namedA34OverlapIso c i).inv ≫ namedA34FourthLeg c i ≫ namedA34FourthIntoIndependentOld c i := by
  let p := namedA34ThirdToAtlas c i
  let ell := Spec.map (originalSixPairFstRing K (some (2 : Fin 5)) (some (3 : Fin 5)))
  let r := Spec.map (originalSixPairSndRing K (some (2 : Fin 5)) (some (3 : Fin 5)))
  let j₃ := originalSixChartOpen K (some (2 : Fin 5))
  let j₄ := originalSixChartOpen K (some (3 : Fin 5))
  let e := (nativeToIndependentOldRawIso K).hom
  have hl : p ≫ ell = namedA34ThirdLeg c i ≫ namedA34ChartThirdSpecialization c i :=
    namedA34ThirdToAtlas_first c i
  have hr : p ≫ r =
      (namedA34OverlapIso c i).inv ≫ namedA34FourthLeg c i ≫ namedA34ChartFourthSpecialization c i := by
    have hs : r = vAtlasT K 2 3 ≫ vAtlasF K 3 2 := by
      simp only [r, originalSixPairSndRing, vAtlasT, vAtlasF, pivotOpen, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
    rw [hs]
    exact namedA34ThirdToAtlas_second c i
  have h : ell ≫ j₃ = r ≫ j₄ :=
    (originalSixPairRing_native_pullback K (some (2 : Fin 5)) (some (3 : Fin 5))).w
  change namedA34ThirdLeg c i ≫ namedA34ChartThirdSpecialization c i ≫ j₃ ≫ e =
    (namedA34OverlapIso c i).inv ≫ namedA34FourthLeg c i ≫ namedA34ChartFourthSpecialization c i ≫ j₄ ≫ e
  calc
    _ = (p ≫ ell) ≫ j₃ ≫ e := by rw [hl, Category.assoc]
    _ = p ≫ (ell ≫ j₃) ≫ e := by simp only [Category.assoc]
    _ = p ≫ (r ≫ j₄) ≫ e := by rw [h]
    _ = (p ≫ r) ≫ j₄ ≫ e := by simp only [Category.assoc]
    _ = _ := by simp only [hr, Category.assoc]

theorem namedA34FourthIndependentOld_glues :
    namedA34FourthLeg c i ≫ namedA34FourthIntoIndependentOld c i =
      (namedA34OverlapIso c i).hom ≫ namedA34ThirdLeg c i ≫ namedA34ThirdIntoIndependentOld c i := by
  have h := congrArg (fun f : namedA34ThirdOverlap c i ⟶ independentOldRawScheme K =>
    (namedA34OverlapIso c i).hom ≫ f) (namedA34ThirdIndependentOld_glues c i)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h.symm

theorem namedA34ThirdIndependentOld_reads_wire :
    namedA34ThirdIntoIndependentOld c i ≫ independentOldRawWireProjection K =
      namedA34ChartThirdSpecialization c i ≫ Spec.map (originalSixChartScalar K (some (2 : Fin 5))) := by
  rw [namedA34ThirdIntoIndependentOld, Category.assoc, Category.assoc,
    nativeToIndependentOldRawIso_over_wire, originalSixChartRing_actual_projection]
  rfl

theorem namedA34FourthIndependentOld_reads_wire :
    namedA34FourthIntoIndependentOld c i ≫ independentOldRawWireProjection K =
      namedA34ChartFourthSpecialization c i ≫ Spec.map (originalSixChartScalar K (some (3 : Fin 5))) := by
  rw [namedA34FourthIntoIndependentOld, Category.assoc, Category.assoc,
    nativeToIndependentOldRawIso_over_wire, originalSixChartRing_actual_projection]
  rfl

#print axioms namedA34ThirdIndependentOld_glues
#print axioms namedA34FourthIndependentOld_glues
#print axioms namedA34ThirdIndependentOld_reads_wire
#print axioms namedA34FourthIndependentOld_reads_wire

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34IntoIndependentOld
