import HigherReconstruction.DiagonalBRTVOriginalChartLiteralSelectedProbeMarkedEnd21
import HigherReconstruction.DiagonalBRTVSelectedPairEntryStitchSignedRows21
import HigherReconstruction.DiagonalTargetSplit

/-! At the actual right literal Z the dg End comparison and the cohomology
transport of the original signed retract use exactly the same entry arrow,
both colours, and both Stitch projections. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalDGA PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open DiagonalClasses (cls)
open scoped BigOperators
universe u v w

private abbrev selectedPairHomAddCommMonoid21 {k₀ : Type u} [Field k₀] {L₀ : Type w}
    (L : Table.{u,v,w} k₀ L₀) (a b : L₀) (n : ℤ) :
    AddCommMonoid (L.Hom a b n) := inferInstance

variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChartLiteralSelectedProbeMarkedEndRows21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z)
    (hSplit : PointRecovery.Retracts V.val (PointRecovery.point C.hb)) :
    let A := C.geometry.dg.full (originalChartSelectedProbePair21 C V)
    let F := originalChartSelectedProbePairEntryArrow21 C hc V
    let m := originalChartLiteralSelectedProbePairMatch21 C hc qR V Z hE
    let M := (originalChartLiteralPointHull21 C).dg.full (originalLiteralSelectedProbePair21 C Z)
    Zigzag (C.geometry.dg.atLabel V) ((ordinary C.F).model.dg.atLabel Z.val) ∧
    ∃ (D : Type) (_ : Fintype D) (d : D → ℤ)
      (i : ∀ j, A.ZMap true false (d j)) (p : ∀ j, A.ZMap false true (-(d j)))
      (h : (A.hom true true).X (-1)),
      ((∑ j, A.m (neg_add_cancel (d j)) (p j).val (i j).val) - A.id true =
        (A.hom true true).d (-1) h) ∧
      let i' := fun j => Table.Stitch.entryMatchH21 m F true false (d j)
        (cls (A.hom true false) (d j) (i j))
      let p' := fun j => Table.Stitch.entryMatchH21 m F false true (-(d j))
        (cls (A.hom false true) (-(d j)) (p j))
      letI : AddCommMonoid (M.Hom true true 0) :=
        selectedPairHomAddCommMonoid21 M true true 0
      ((∑ j, M.comp (neg_add_cancel (d j)) (p' j) (i' j)) = M.ident true) ∧
      (∀ a b : D,
        Table.Stitch.entryMatchH21 m F false false (d a + -(d b))
          (cls (A.hom false false) (d a + -(d b)) (A.zcomp rfl (i a) (p b))) =
        M.comp rfl (i' a) (p' b)) := by
  intro A F m M
  refine ⟨originalChartLiteralSelectedProbeEndZigzag21 C hc qR V Z hE,?_⟩
  obtain ⟨D,inst,d,a,b,ha,hb,h,hs⟩ := hSplit
  letI : Fintype D := inst
  let i : ∀ j, A.ZMap true false (d j) := fun j => ⟨a j,ha j⟩
  let p : ∀ j, A.ZMap false true (-(d j)) := fun j => ⟨b j,hb j⟩
  have hs₀ : (∑ j, A.m (neg_add_cancel (d j)) (p j).val (i j).val) - A.id true =
      (A.hom true true).d (-1) h := hs
  exact ⟨D,inst,d,i,p,h,hs₀,Table.Stitch.entryMatchH_closedSignedRows21 m F d i p h hs₀⟩

#print axioms originalChartLiteralSelectedProbeMarkedEndRows21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
