import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntry21
import HigherReconstruction.DiagonalBRTVLiteralPrintedCoordinateHullCenter21
import HigherReconstruction.DiagonalGraphTable
import HigherReconstruction.DiagonalGraphStrict

/-! The two actual coefficient cycles glue to one strict central
family on Keller's given upper-triangular graph. Its unique mixed
direction uses the exact raw entry map, not a center transport. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}

def strictOfRawLegs21 (F : L.Embedding M) (l : L.Strict) (r : M.Strict)
    (hscalar : ∀ x, F.push x x 0 (l.z x).val = (r.z (F.obj x)).val) : (glue F).Strict where
  z
    | .inl x => l.z x
    | .inr y => r.z y
  commute {x y n} f := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact l.commute f
      | inr y => rfl
    | inr x =>
      cases y with
      | inl y =>
        change M.m (zero_add n) (F.push y y 0 (l.z y).val) f =
          M.m (add_zero n) f (r.z x).val
        rw [hscalar y]
        exact r.commute f
      | inr y => exact r.commute f

theorem strictOfRawLegs_left21 (F : L.Embedding M) (l : L.Strict) (r : M.Strict)
    (h : ∀ x, F.push x x 0 (l.z x).val = (r.z (F.obj x)).val) (x : S) :
    (left F).push x x 0 (l.z x).val = ((strictOfRawLegs21 F l r h).z (.inl x)).val :=
  rfl

theorem strictOfRawLegs_right21 (F : L.Embedding M) (l : L.Strict) (r : M.Strict)
    (h : ∀ x, F.push x x 0 (l.z x).val = (r.z (F.obj x)).val) (y : T) :
    (right F).push y y 0 (r.z y).val = ((strictOfRawLegs21 F l r h).z (.inr y)).val :=
  rfl

#print axioms strictOfRawLegs21
#print axioms strictOfRawLegs_left21
#print axioms strictOfRawLegs_right21
end HigherReconstruction.PointRecovery.Morita.Table.Graph

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

def literalPrintedHullCoordinateStrict21 (hb : Splits F b) (i : I) :
    (literalPrintedCoordinateHull21 hb).dg.Strict where
  z Q := (Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z Q.val
  commute f :=
    (Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).commute f

#print axioms literalPrintedHullCoordinateStrict21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

omit [CharZero k] in
theorem originalChartLiteralHullEntry_axisRaw21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) (i : I) (X : C.geometry.Obj) :
    let q := originalChartLiteralHullEntryQE21 C hc
    q.toEmbedding.push X X 0 ((C.axis i).z X).val =
      ((literalPrintedHullCoordinateStrict21 C.hb i).z (q.obj X)).val :=
  Z2.framedLiteralEntry_scalarCycle21 (algebraMap k (P k I)) C.F C.thick (MvPowerSeries.X i) X

def originalChartLiteralHullAxisGraphStrict21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) (i : I) :
    (Table.Graph.glue (originalChartLiteralHullEntryQE21 C hc).toEmbedding).Strict :=
  Table.Graph.strictOfRawLegs21 (originalChartLiteralHullEntryQE21 C hc).toEmbedding
    (C.axis i) (literalPrintedHullCoordinateStrict21 C.hb i)
    (originalChartLiteralHullEntry_axisRaw21 C hc i)

#print axioms originalChartLiteralHullEntry_axisRaw21
#print axioms originalChartLiteralHullAxisGraphStrict21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
