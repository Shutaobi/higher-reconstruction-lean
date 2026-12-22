import HROriginalKMOriginalFieldFibreMap

/-! The over-wire field map also respects the independently defined
first-arc chart arrow. This is a uniqueness check on the existing
actual arc pushout, not a new base-change construction. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K E E' F : Type u} [Field K] [CharZero K] [CommRing E] [CommRing E'] [Field F]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E')
variable (a : E →+* E') (ha : a.comp q = q')
variable (i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

theorem originalChartFieldFibre_arc_reads_target (x : Surface c) :
    originalChartFieldFibre_arc c q i hi ρ (affineTargetToFirstArc c q i hi x) =
      originalChartFieldFibre_scalar c q i hi ρ (ρ (morphism c x)) :=
  (congrArg (fun (b : CommRingCat.of (Surface c) ⟶ CommRingCat.of
      (originalChartFieldFibreRing c q i hi ρ)) => b.hom x)
    (originalChartFieldFibre_isPushout c q i hi ρ).w).symm

theorem originalChartFieldFibreMap_arc :
    (originalChartFieldFibreMap c q q' a ha i hi ρ).comp (originalChartFieldFibre_arc c q i hi ρ) =
      (originalChartFieldFibre_arc c q' i hi ρ).comp (originalChart_firstArcMap c q q' a ha) := by
  let T' := originalChartFieldFibreRing c q' i hi ρ
  let m := originalChartFieldFibreMap c q q' a ha i hi ρ
  let L : firstArcTensor c q →+* T' := m.comp (originalChartFieldFibre_arc c q i hi ρ)
  let R : firstArcTensor c q →+* T' :=
    (originalChartFieldFibre_arc c q' i hi ρ).comp (originalChart_firstArcMap c q q' a ha)
  change L = R
  apply congrArg (fun (k : CommRingCat.of (firstArcTensor c q) ⟶ CommRingCat.of T') => k.hom)
  apply (originalChart_arc_overWire_isPushout c q i hi).hom_ext
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change m (originalChartFieldFibre_oldWireRead c q i hi ρ x) =
      originalChartFieldFibre_arc c q' i hi ρ
        (originalChart_firstArcMap c q q' a ha (chartToFirstArcTensor c q x))
    rw [originalChartFieldFibreMap_old, originalChart_firstArcMap_reads_chart]
    rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have h : originalChart_firstArcMap c q q' a ha (affineTargetToFirstArc c q i hi x) =
        affineTargetToFirstArc c q' i hi x :=
      DFunLike.congr_fun (originalChart_firstArcMap_over_actual_target c q q' a ha i hi) x
    change m (originalChartFieldFibre_arc c q i hi ρ (affineTargetToFirstArc c q i hi x)) =
      originalChartFieldFibre_arc c q' i hi ρ
        (originalChart_firstArcMap c q q' a ha (affineTargetToFirstArc c q i hi x))
    rw [h, originalChartFieldFibre_arc_reads_target, originalChartFieldFibre_arc_reads_target,
      originalChartFieldFibreMap_scalar]

#print axioms originalChartFieldFibre_arc_reads_target
#print axioms originalChartFieldFibreMap_arc
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
