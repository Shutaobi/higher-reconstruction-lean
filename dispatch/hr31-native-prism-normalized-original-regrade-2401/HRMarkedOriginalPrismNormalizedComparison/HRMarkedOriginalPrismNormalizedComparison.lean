import HigherReconstruction.HRMarkedOriginalPrismNormalizedWord

/-! After the actual all-word sign calculation, the normalized literal
prism boundary corrects the original graph pair. The same original
comparison C.ad therefore sends the left native Hochschild class to
the right native class for every genuine graph cycle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian DiagonalWeights DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar.Paint.Signed Table.Walk Table.Graph
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
  {p : ℤ}

theorem audit_original_prism_native_boundary (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    ∀ v, corestrict ((fullSource b).bar.diff (p-1) (auditOriginalPrismLiftNormalized C c)
      ((toFull C.ad).arrow.f v)) =
      corestrict ((toFull C.ad).arrow.error (auditOriginalGraphLeftBar C c).val
        (auditOriginalGraphRightBar C c).val v) := by
  let L := (corestrict.comp ((fullSource b).bar.diff (p-1)
    (auditOriginalPrismLiftNormalized C c))).comp ((toFull C.ad).arrow.f)
  let R := corestrict.comp ((toFull C.ad).arrow.error (auditOriginalGraphLeftBar C c).val
    (auditOriginalGraphRightBar C c).val)
  have h : L = R := by
    apply HHBarMap.ext_word
    intro xs
    rw [← spell_glyphs (frame C.ad) xs]
    exact audit_original_prism_normalized_word C c (glyphs (frame C.ad) xs) rfl
  intro v
  exact LinearMap.congr_fun h v

theorem audit_original_prism_graph_native_comparison (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    (comparison C.ad).equiv p ((source C.ad).bar.cls p (auditOriginalGraphLeftBar C c)) =
      (fullSource b).bar.cls p (auditOriginalGraphRightBar C c) :=
  (comparison C.ad).audit_native_comparison_of_corestrict_boundary
    (auditOriginalGraphLeftBar C c) (auditOriginalGraphRightBar C c) (auditOriginalPrismLiftNormalized C c)
    (audit_original_prism_normalized_form C c) (audit_original_prism_native_boundary C c)

#print axioms audit_original_prism_native_boundary
#print axioms audit_original_prism_graph_native_comparison
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
