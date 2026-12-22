import HigherReconstruction.HRMarkedOriginalPrismAuxiliaryReadback
import HigherReconstruction.DiagonalPaintKeller

/-! Identify the *chosen* reduced restriction in the original chart's
Keller package with the inverse of the native auxiliary comparison on the
actual degree-zero class. Right graph surjectivity supplies a real
representative for every input; no independently chosen HH lift occurs. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian DiagonalWeights DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table
open PointRecovery.Morita.Hoch (left_total right_total Panels)
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar.Paint Table.Walk Table.Graph
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} {C : Chart T b} {Pₛ : Panels.{u,max u v,(max u v)+1} k}
  (D : C.RawKeller Pₛ)

private abbrev auditChosenSmallMatrix31 :=
  C.pathMatrix Pₛ (D).reduced (D).ordinary

theorem audit_pathMatrix_auxiliary_sameClass31 (y : (auditChosenSmallMatrix31 D).middle.Rep) :
    C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) ((auditChosenSmallMatrix31 D).left y)) =
      (fullSource b).bar.cls (-1) ((auditChosenSmallMatrix31 D).right y) := by
  let c : Walk.Cycle (glue C.smallArrow) 0 := y.down
  let X := Cycle.restrict (left_total C.smallArrow) c
  let Y := Cycle.restrict (right_total C.smallArrow) c
  have hX : (auditChosenSmallMatrix31 D).left y = MonoObject.symbolAt (frame C.ad) X :=
    (MonoObject.symbol_unique (frame C.ad) X _).2 ((D).reduced.literal X)
  have hY : (auditChosenSmallMatrix31 D).right y = MonoObject.symbolAt (fullFrame b) Y :=
    (MonoObject.symbol_unique (fullFrame b) Y _).2 ((D).ordinary.literal Y)
  rw [hX,hY]
  exact audit_original_graph_auxiliary_degree_zero31 C c

theorem audit_pathMatrix_auxiliary_leftInverse31 (x : (fullValues b).X (-1)) :
    C.auxiliary.run (-1) ((auditChosenSmallMatrix31 D).reduced.pull.run (-1) x) = x := by
  obtain ⟨y,hy⟩ := (auditChosenSmallMatrix31 D).middle.onto (((auditChosenSmallMatrix31 D).r.inv (auditChosenSmallMatrix31 D).bijR).run (-1) x)
  have hr : (fullSource b).bar.cls (-1) ((auditChosenSmallMatrix31 D).right y) = x := by
    rw [← (auditChosenSmallMatrix31 D).toR,hy,(auditChosenSmallMatrix31 D).r.after_inv]
  have h₁ := (auditChosenSmallMatrix31 D).same_class y
  have h₂ := audit_pathMatrix_auxiliary_sameClass31 D y
  rw [hr] at h₁ h₂
  rw [h₁]
  exact h₂

theorem audit_rawKeller_small_is_auxiliary_inv31 (x : (fullValues b).X (-1)) :
    (D).keller.small.pull.run (-1) x = (C.auxiliary.inv C.auxiliary_bij).run (-1) x := by
  apply (C.auxiliary_bij (-1)).injective
  rw [C.auxiliary.after_inv]
  exact audit_pathMatrix_auxiliary_leftInverse31 D x

#print axioms audit_pathMatrix_auxiliary_sameClass31
#print axioms audit_pathMatrix_auxiliary_leftInverse31
#print axioms audit_rawKeller_small_is_auxiliary_inv31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
