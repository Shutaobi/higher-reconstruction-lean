import HigherReconstruction.DiagonalBRTVFramedHullThickEquality21
import HigherReconstruction.DiagonalPaintGlobal
import HigherReconstruction.DiagonalWalkPoint

/-! The selected singleton is the literal End table at that very probe.
Keller's density clause is applied to the original context by equality
of native support predicates, not to a newly chosen category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open PointRecovery Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open FormalDiagonalHessian
open Table.Walk

universe u v w
variable {k : Type u} [Field k]

def selectedLiteralFullAt21 {S : Type w} (L : Table.{u,v,w} k S) (x : S) :
    (Table.single (L.atLabel x)).Embedding L where
  obj _ := x
  arrow := Table.identity _

theorem selectedLiteralFullAt_total21 {S : Type w} (L : Table.{u,v,w} k S) (x : S) :
    Total (selectedLiteralFullAt21 L x) := by
  intro i j n
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

theorem denseAcross_of_sameNativeThick21 (P : Uniform.{u,v} k)
    {A : Type (max u v)} [CommRing A] {p : Periodic A}
    (φ : k →+* A) (K : Probe A p) {J : Probe A p → Prop} (e : J = Cones.Thick φ K)
    {E : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single E).Embedding (framed φ J).dg) (hF : Total F)
    (hK : (F.obj ()).val = K) :
    (P.panels.across (C := solo E) (D := framed φ J) F hF).run.Bij := by
  subst J
  exact P.dense φ K F hF hK

#print axioms selectedLiteralFullAt21
#print axioms selectedLiteralFullAt_total21
#print axioms denseAcross_of_sameNativeThick21
end HigherReconstruction.PointRecovery.Morita.Hoch

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalCurved DiagonalWeights
open DiagonalPowerBoxes
open PointRecovery PointRecovery.Morita

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem actualSameChartKellerCuts_bij21 (C : Chart T b) (P : Hoch.Uniform.{u,v} k)
    (V : C.geometry.Obj) (hV : C.geometry.dg.Hull V C.Kpoint) :
    (C.atGenerator P.panels).run.Bij ∧
      (P.panels.across (C := Hoch.solo (C.geometry.dg.atLabel V)) (D := C.geometry)
        (Hoch.selectedLiteralFullAt21 C.geometry.dg V)
        (Hoch.selectedLiteralFullAt_total21 C.geometry.dg V)).run.Bij := by
  let φ := algebraMap k (R k I)
  have hP : C.thick = Cones.Thick φ V.val :=
    Slice.framedThick_eq_of_internalReverseHull21 φ (PointRecovery.point C.hb) V hV
  refine ⟨P.dense φ (PointRecovery.point C.hb) C.wholeIn C.whole_total rfl, ?_⟩
  exact Hoch.denseAcross_of_sameNativeThick21 P φ V.val hP
    (Hoch.selectedLiteralFullAt21 C.geometry.dg V) (Hoch.selectedLiteralFullAt_total21 C.geometry.dg V) rfl

#print axioms actualSameChartKellerCuts_bij21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
