import HigherReconstruction.DiagonalBRTVLiteralNativeScalarChartRead21
import HigherReconstruction.DiagonalSupportChart

/-! The original free-to-literal entry map reads the same coefficient
scalar center on every object of the original chart. This statement
does not identify an independently restricted Coker zigzag with that
entry map on centers. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Embedding
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}

private theorem restrictCenter_eq_of_scalarImages21 (E : L.Embedding M) (z : M.Center) (w : L.Center)
    (h : ∀ x, z.val (E.obj x) = E.mapH x x (w.val x)) :
    E.restrictCenter z = w := by
  apply Table.Center.ext
  intro x
  exact (E.mapH x x).injective ((E.on_image z x).trans (h x))

#print axioms restrictCenter_eq_of_scalarImages21
end HigherReconstruction.PointRecovery.Morita.Table.Embedding

namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
open DiagonalClasses (cls onH onH_cls)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) (F : A)

def framedLiteralEntry21 (P : Probe A (AddMonoidAlgebra.single 1 F) → Prop) :
    (framed φ P).dg.Embedding (literal φ F).dg where
  obj X := (entryMap φ F).obj X.val
  arrow := (entryMap φ F).arrow.restrict (fun X : Subtype P => X.val)

theorem framedLiteralEntry_scalarCycle21
    (P : Probe A (AddMonoidAlgebra.single 1 F) → Prop) (a : A) (X : Subtype P) :
    ((framedLiteralEntry21 φ F P).arrow.f X X).app 0 (Morita.scalarCycle φ P a X).val =
      ((literalNativeStrictScalar21 φ F a).z ((framedLiteralEntry21 φ F P).obj X)).val := by
  let Q : Label F := ULift.up (fold X.val)
  let C := chart φ F
  change C.e Q Q 0 (replaceAr X.val X.val 0 (a • idP X.val)) =
    ((literalNativeStrictScalar21 φ F a).z Q).val
  rw [map_smul,change_id]
  exact (literalNativeStrictScalar_chartModelId21 φ F a Q).symm

theorem framedLiteralEntry_scalarCenter21
    (P : Probe A (AddMonoidAlgebra.single 1 F) → Prop) (a : A) :
    (framedLiteralEntry21 φ F P).restrictCenter ((literalNativeStrictScalar21 φ F a).jet.center) =
      Morita.scalar φ P a := by
  let E := framedLiteralEntry21 φ F P
  let z := (literalNativeStrictScalar21 φ F a).jet.center
  apply Table.Embedding.restrictCenter_eq_of_scalarImages21 E z (Morita.scalar φ P a)
  intro X
  change Table.degreeZero ((literalNativeStrictScalar21 φ F a).z (E.obj X)) =
    onH (E.arrow.f X X) 0 (Table.degreeZero (Morita.scalarCycle φ P a X))
  simp only [Table.degreeZero,onH_cls]
  apply congrArg (cls ((literal φ F).dg.hom (E.obj X) (E.obj X)) 0)
  apply Subtype.ext
  exact (framedLiteralEntry_scalarCycle21 φ F P a X).symm

#print axioms framedLiteralEntry21
#print axioms framedLiteralEntry_scalarCycle21
#print axioms framedLiteralEntry_scalarCenter21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalOrdinary PointRecovery.Morita
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

omit [CharZero k] in
theorem originalChartLiteralRawEntry_coordinate_center21 (C : Chart T b) (i : I) :
    (Z2.framedLiteralEntry21 (algebraMap k (P k I)) C.F C.thick).restrictCenter
      ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) C.F (MvPowerSeries.X i)).jet.center) =
    C.acting (P₀:=C.thick) i :=
  Z2.framedLiteralEntry_scalarCenter21 (algebraMap k (P k I)) C.F C.thick (MvPowerSeries.X i)

#print axioms originalChartLiteralRawEntry_coordinate_center21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
