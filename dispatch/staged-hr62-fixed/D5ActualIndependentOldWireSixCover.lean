import HROriginalKMIndependentOldRawIsoOverWire
import HROriginalKMSixChartSurfaceRingDiagram

/-! The same six original affine charts are an actual open cover
of the independent old raw graph, over the exact original Wire
projection. Use the verified comparison, not an equality of objects. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMNamedSixFaithfulTarget
universe u
variable (K : Type u) [Field K] [CharZero K]

def independentOldWireSixIncl (a : Option (Fin 5)) :
    Spec (originalSixChartRing K a) ⟶ independentOldRawScheme K :=
  originalSixChartOpen K a ≫ (nativeToIndependentOldRawIso K).hom

theorem independentOldWireSixIncl_open (a : Option (Fin 5)) :
    IsOpenImmersion (independentOldWireSixIncl K a) := by
  haveI : IsOpenImmersion (originalSixChartOpen K a) := by
    cases a with
    | none => exact literalSixChartIncl_open K none
    | some r => exact literalSixChartIncl_open K (some r)
  unfold independentOldWireSixIncl
  infer_instance

theorem independentOldWireSixIncl_reads (a : Option (Fin 5)) :
    independentOldWireSixIncl K a ≫ independentOldRawWireProjection K =
      Spec.map (originalSixChartScalar K a) := by
  rw [independentOldWireSixIncl, Category.assoc, nativeToIndependentOldRawIso_over_wire]
  change originalSixChartOpen K a ≫ literalSixChartToFirst K ≫ toOriginalHypersurface K = _
  exact (originalSixChartRing_actual_projection K a).symm

theorem independentOldWireSixCover_points (x : independentOldRawScheme K) :
    ∃ (a : Option (Fin 5)) (y : Spec (originalSixChartRing K a)), (independentOldWireSixIncl K a).base y = x := by
  let e := nativeToIndependentOldRawIso K
  obtain ⟨a, y, hy⟩ := literalSixChartCover K (e.inv.base x)
  have read : e.hom.base (e.inv.base x) = x := by
    rw [← Scheme.comp_base_apply, Iso.inv_hom_id]
    rfl
  cases a with
  | none =>
      refine ⟨none, y, ?_⟩
      change (literalSixChartIncl K none ≫ e.hom).base y = x
      rw [Scheme.comp_base_apply, hy]
      exact read
  | some r =>
      refine ⟨some r, y, ?_⟩
      change (literalSixChartIncl K (some r) ≫ e.hom).base y = x
      rw [Scheme.comp_base_apply, hy]
      exact read

def independentOldWireSixCover : Scheme.OpenCover.{0} (independentOldRawScheme K) :=
  Scheme.Cover.mkOfCovers (Option (Fin 5)) (fun a => Spec (originalSixChartRing K a))
    (independentOldWireSixIncl K) (independentOldWireSixCover_points K) (independentOldWireSixIncl_open K)

#print axioms independentOldWireSixIncl_open
#print axioms independentOldWireSixIncl_reads
#print axioms independentOldWireSixCover_points
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
