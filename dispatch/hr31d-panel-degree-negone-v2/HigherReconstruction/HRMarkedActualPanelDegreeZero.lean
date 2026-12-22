import HigherReconstruction.DiagonalWalkMatrix
import HigherReconstruction.DiagonalSignedCoordinates

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch

universe u v r w t
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    (P₀ : Hoch.Model.{u,max u v,0,r} (Table.single U))

private def actualZeroMap (x : P₀.groups.X (-1)) : D.bar.HH (-1) :=
  D.bar.cls (-1) (MonoObject.symbolAt N (Classical.choose (P₀.onto x)))

private theorem actualZeroMap_cls (c : Walk.Cycle (Table.single U) 0) :
    actualZeroMap N P₀ (P₀.cls c) = D.bar.cls (-1) (MonoObject.symbolAt N c) := by
  change D.bar.cls (-1) (MonoObject.symbolAt N (Classical.choose (P₀.onto (P₀.cls c)))) = _
  apply (exact_symbol N _ _).mpr
  apply (P₀.exactness _ _).mp
  exact Classical.choose_spec (P₀.onto (P₀.cls c))

private theorem actualZeroMap_bij : Function.Bijective (actualZeroMap N P₀) := by
  constructor
  · intro x y h
    obtain ⟨c,rfl⟩ := P₀.onto x
    obtain ⟨d,rfl⟩ := P₀.onto y
    have e := (actualZeroMap_cls N P₀ c).symm.trans (h.trans (actualZeroMap_cls N P₀ d))
    exact (P₀.exactness c d).mpr ((exact_symbol N c d).mp e)
  · intro x
    obtain ⟨z,rfl⟩ := D.bar.cls_surjective (-1) x
    refine ⟨P₀.cls (zeroDown (toWalk N z)), ?_⟩
    rw [actualZeroMap_cls, all_symbols]

/-- The set-level comparison on the original panel's degree −1.
No coordinate, grading, or transfer input is added to the panel. -/
def audit_panel_zero_equiv : P₀.groups.X (-1) ≃ D.bar.HH (-1) :=
  Equiv.ofBijective (actualZeroMap N P₀) (actualZeroMap_bij N P₀)

theorem audit_panel_zero_class (c : Walk.Cycle (Table.single U) 0) :
    audit_panel_zero_equiv N P₀ (P₀.cls c) =
      D.bar.cls (-1) (MonoObject.symbolAt N c) :=
  actualZeroMap_cls N P₀ c

/-- Any future graded comparison preserving the actual class maps
must restrict to precisely this degree −1 function. -/
theorem audit_panel_zero_unique (f : P₀.groups.X (-1) → D.bar.HH (-1))
    (hf : ∀ c, f (P₀.cls c) = D.bar.cls (-1) (MonoObject.symbolAt N c)) :
    f = fun x => audit_panel_zero_equiv N P₀ x := by
  funext x
  obtain ⟨c,rfl⟩ := P₀.onto x
  exact (hf c).trans (audit_panel_zero_class N P₀ c).symm

variable {P₀} {S : Type w} {M : Table.{u,max u v,w} k S}

/-- Literal pullback on the very same cycle before taking its class. -/
theorem audit_panel_zero_pull {F : (Table.single U).Embedding M} {q : Total F}
    {Q : Hoch.Model.{u,max u v,w,t} M} (H : FullMap F q P₀ Q) (x : Walk.Cycle M 0) :
    audit_panel_zero_equiv N P₀ (H.run.run (-1) (Q.cls x)) =
      D.bar.cls (-1) (MonoObject.symbolAt N (Walk.Cycle.restrict q x)) := by
  rw [H.induces]
  exact audit_panel_zero_class N P₀ _

#print axioms audit_panel_zero_equiv
#print axioms audit_panel_zero_class
#print axioms audit_panel_zero_unique
#print axioms audit_panel_zero_pull
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch
open DiagonalBar.Paint.Signed
open Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b : I → P k I} {T : Finset I}
  (C : Chart T b) (P₀ : Panels.{u,max u v,(max u v)+1} k)
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200

/-- The ordinary endpoint of the actual generator inclusion. -/
theorem audit_same_panel_generator_class (x : HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle C.geometry.dg 0) :
    audit_panel_zero_equiv (fullFrame b) (P₀.small.atCat (solo (ordinaryAlgebra b)))
      ((C.atGenerator P₀).run.run (-1) ((P₀.large.atCat C.geometry).cls x)) =
    (fullSource b).bar.cls (-1)
      (DiagonalBar.Paint.MonoObject.symbolAt (fullFrame b) (HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle.restrict C.whole_total x)) :=
  audit_panel_zero_pull (fullFrame b) (C.atGenerator P₀) x

/-- The reduced endpoint of the actual triangular graph. -/
theorem audit_same_panel_left_class (x : HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle ((gluing C.smallEquivalence).dg) 0) :
    audit_panel_zero_equiv (frame C.ad) (P₀.small.atCat (solo (algebra C.ad)))
      ((C.leftSmall P₀).run.run (-1) ((P₀.small.atCat (gluing C.smallEquivalence)).cls x)) =
    (source C.ad).bar.cls (-1)
      (DiagonalBar.Paint.MonoObject.symbolAt (frame C.ad)
        (HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle.restrict (left_total C.smallArrow) x)) :=
  audit_panel_zero_pull (frame C.ad) (C.leftSmall P₀) x

/-- The ordinary endpoint of the very same triangular graph. -/
theorem audit_same_panel_right_class (x : HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle ((gluing C.smallEquivalence).dg) 0) :
    audit_panel_zero_equiv (fullFrame b) (P₀.small.atCat (solo (ordinaryAlgebra b)))
      ((C.rightSmall P₀).run.run (-1) ((P₀.small.atCat (gluing C.smallEquivalence)).cls x)) =
    (fullSource b).bar.cls (-1)
      (DiagonalBar.Paint.MonoObject.symbolAt (fullFrame b)
        (HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle.restrict (right_total C.smallArrow) x)) :=
  audit_panel_zero_pull (fullFrame b) (C.rightSmall P₀) x

#print axioms audit_same_panel_generator_class
#print axioms audit_same_panel_left_class
#print axioms audit_same_panel_right_class
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
