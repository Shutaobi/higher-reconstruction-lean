import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntry21
import HigherReconstruction.DiagonalBRTVRouteCarriesCancelSameRight21

/-! The literal full cut and the exact two colours of the selected
right probe. The printed point uses the reflexive match on that label.
Only the other colour uses the same-right cancellation of the supplied
carry; neither V nor Z is selected again. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

abbrev originalChartSelectedProbePair21 (C : Chart T b) (V : C.geometry.Obj) :
    Bool → C.geometry.Obj := fun i => if i then V else C.Kpoint

abbrev originalLiteralSelectedProbePair21 (C : Chart T b)
    (Z : (originalChartLiteralPointHull21 C).Obj) :
    Bool → (originalChartLiteralPointHull21 C).Obj :=
  fun i => if i then Z else ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩

def originalChartLiteralSelectedProbePairMatch21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z) :
    ∀ i : Bool, (originalChartLiteralPointHull21 C).dg.Match
      ((originalChartLiteralHullEntryQE21 C hc).obj (originalChartSelectedProbePair21 C V i))
      (originalLiteralSelectedProbePair21 C Z i) := by
  let H := originalChartLiteralPointHull21 C
  let q : QuasiEquivalence C.geometry H := originalChartLiteralHullEntryQE21 C hc
  let K₁ : H.Obj := ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩
  intro i
  cases i
  · change H.dg.Match (q.obj C.Kpoint) K₁
    have hK : q.obj C.Kpoint = K₁ := Subtype.ext rfl
    exact Eq.mpr (congrArg (fun X : H.Obj => H.dg.Match X K₁) hK) (Table.Match.refl H.dg K₁)
  · change H.dg.Match (q.obj V) Z
    have hq : (Route.forward q).carries V Z :=
      Route.carries_of_sameRight_cancel21 (originalChartLiteralHullEntryRoute21 C hc) qR hE
    exact Classical.choice (show Nonempty (H.dg.Match (q.obj V) Z) from hq)

#print axioms originalChartLiteralSelectedProbePairMatch21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
