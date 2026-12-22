import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalWalkDegree
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31

/-! A single actual right scalar zero-ary cocycle, evaluated on the
fixed transported literal label and the actual printed Fold label.
It uses the original coefficient-ring scalar, not the base-field
image of a residue. No match between the two labels is claimed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) (F a : A)

private def literalModelStrictScalar21 : (modelCat φ F).dg.Strict where
  z Q := ⟨a • idP (castProbe Q),by
    change (H (castProbe Q) (castProbe Q)).d 0 (a • idP (castProbe Q)) = 0
    rw [map_smul,idP_closed,smul_zero]⟩
  commute {x y n} f := by
    let g : Ar (castProbe x) (castProbe y) n := f
    change op (zero_add n) (a • idP (castProbe y)) g =
      op (add_zero n) g (a • idP (castProbe x))
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

def literalNativeStrictScalar21 : (literal φ F).dg.Strict where
  z Q :=
    let C := chart φ F
    let s := literalModelStrictScalar21 φ F a
    ⟨C.e Q Q 0 (s.z Q).val,by
      change (C.hom Q Q).d 0 (C.e Q Q 0 (s.z Q).val) = 0
      rw [C.on_d,(s.z Q).property,map_zero]⟩
  commute {x y n} g := by
    let C := chart φ F
    let s := literalModelStrictScalar21 φ F a
    change C.mul (zero_add n) (C.e y y 0 (s.z y).val) g =
      C.mul (add_zero n) g (C.e x x 0 (s.z x).val)
    obtain ⟨v,rfl⟩ := (C.e x y n).surjective g
    calc
      _ = C.e x y n ((modelCat φ F).dg.m (zero_add n) (s.z y).val v) :=
        C.on_mul (zero_add n) (s.z y).val v
      _ = C.e x y n ((modelCat φ F).dg.m (add_zero n) v (s.z x).val) :=
        congrArg (C.e x y n) (s.commute v)
      _ = _ := (C.on_mul (add_zero n) v (s.z x).val).symm

def literalNativeScalarWords21 : Table.Walk.Cycle (literal φ F).dg 0 :=
  Table.Walk.Cycle.fromCenter (literalNativeStrictScalar21 φ F a)

open scoped Classical in
theorem literalNativeScalar_emptyRaw21 (Q : Label F) :
    raw φ (q:=Q) (r:=Q) (n:=0) ((literalNativeScalarWords21 φ F a).output Q [] PUnit.unit) =
      a • (1 : Matrix Q.down.size.idx Q.down.size.idx A) := by
  rw [Table.Walk.Cycle.empty]
  change raw φ (q:=Q) (r:=Q) (n:=0)
    (((Table.Walk.Cycle.fromCenter (literalNativeStrictScalar21 φ F a)).jet.z Q).val) = _
  rw [Table.Walk.Cycle.central_head]
  change raw φ (q:=Q) (r:=Q) (n:=0)
    ((chart φ F).e Q Q 0 (a • idP (castProbe Q))) = _
  let z := idP (castProbe Q)
  calc
    _ = matrix (a • z) := read_at φ (q:=Q) (r':=Q) (a • z)
    _ = a • matrix z :=
      congrArg (fun s : Q.down.size.entries Q.down.size A 0 => s.val)
        ((equiv (castProbe Q) (castProbe Q) 0).map_smul a z)
    _ = _ := congrArg (fun M : Matrix Q.down.size.idx Q.down.size.idx A => a • M) (identity (castProbe Q))

#print axioms literalNativeStrictScalar21
#print axioms literalNativeScalarWords21
#print axioms literalNativeScalar_emptyRaw21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

open scoped Classical in
theorem literalTargetCoordinate_on_twoGenerators21 (hb : Splits F b)
    (Z : Z2.Label F) (i : I) :
    let K₀ := nativeAllKoszulPrintedPointLabel31 hb
    let φ := algebraMap k (P k I)
    let c := Z2.literalNativeScalarWords21 φ F (MvPowerSeries.X i)
    Z2.raw φ (q:=Z) (r:=Z) (n:=0) (c.output Z [] PUnit.unit) =
      (MvPowerSeries.X i : P k I) • (1 : Matrix Z.down.size.idx Z.down.size.idx (P k I)) ∧
    Z2.raw φ (q:=K₀) (r:=K₀) (n:=0) (c.output K₀ [] PUnit.unit) =
      (MvPowerSeries.X i : P k I) • (1 : Matrix K₀.down.size.idx K₀.down.size.idx (P k I)) :=
  ⟨Z2.literalNativeScalar_emptyRaw21 (algebraMap k (P k I)) F (MvPowerSeries.X i) Z,
    Z2.literalNativeScalar_emptyRaw21 (algebraMap k (P k I)) F (MvPowerSeries.X i)
      (nativeAllKoszulPrintedPointLabel31 hb)⟩

#print axioms literalTargetCoordinate_on_twoGenerators21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
