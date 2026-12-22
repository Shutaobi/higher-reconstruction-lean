import HigherReconstruction.DiagonalBRTVNativeWordPositiveShiftArrow31
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaConnectingPositiveLifted21

/-! The strict canonical CW arrow transports the literal positive
shift square, with the same degree-one marker and the zero words of
the same ordinary f and its actual signed bounded shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.OmegaCup31
open DiagonalTower (Chain)
open DiagonalClasses (cls onH)
open TableHomLift31 (liftTable)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP

private def fixedCWShiftOutWordCycleForArrow31 (A : BoundedCoh R) :
    (WW).ZMap (nativeShift31 A 1) A 1 :=
  ⟨zeroWord k KP (nativeShiftOut31 A 1), LinearMap.mem_ker.mpr (by
    change wordD31 k KP 1 (zeroWord k KP (nativeShiftOut31 A 1)) = 0
    rw [zeroWord31_d, nativeShiftOut31_closed]
    exact zeroWord31_zero k KP)⟩

private theorem fixedCWPositiveShiftOut_wordClassNatural31 {A B : BoundedCoh R}
    (f : A ⟶ B) :
    let X := nativeShift31 A 1
    let Y := nativeShift31 B 1
    let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
    let x := nativeWordChainCycle31 k KP f
    let y := nativeWordChainCycle31 k KP f₁
    let u := fixedCWShiftOutWordCycleForArrow31 k A
    let v := fixedCWShiftOutWordCycleForArrow31 k B
    (WW).comp (zero_add (1:ℤ)) (Table.degreeZero x) (cls ((WW).hom X A) 1 u) =
      (WW).comp (add_zero (1:ℤ)) (cls ((WW).hom Y B) 1 v) (Table.degreeZero y) := by
  let X := nativeShift31 A 1
  let Y := nativeShift31 B 1
  let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
  let x : (WW).ZMap A B 0 := nativeWordChainCycle31 k KP f
  let y : (WW).ZMap X Y 0 := nativeWordChainCycle31 k KP f₁
  let u : (WW).ZMap X A 1 := fixedCWShiftOutWordCycleForArrow31 k A
  let v : (WW).ZMap Y B 1 := fixedCWShiftOutWordCycleForArrow31 k B
  have h : (WW).m (zero_add (1:ℤ)) x.val u.val = (WW).m (add_zero (1:ℤ)) v.val y.val := by
    change (WW).m (zero_add (1:ℤ)) (nativeWordChainCycle31 k KP f).val
        (zeroWord k KP (nativeShiftOut31 A 1)) =
      (WW).m (add_zero (1:ℤ)) (zeroWord k KP (nativeShiftOut31 B 1))
        (nativeWordChainCycle31 k KP f₁).val
    rw [nativeWordChainCycle_val31, nativeWordChainCycle_val31]
    exact nativeWordPositiveShiftOut_m_natural31 k KP (show Chain A.cochain B.cochain from f)
  exact ((WW).comp_cls (zero_add (1:ℤ)) x u).trans
    ((congrArg (cls ((WW).hom X B) 1) (Subtype.ext h)).trans
      ((WW).comp_cls (add_zero (1:ℤ)) v y).symm)

variable [IsLocalRing R] {I : Type u} [Fintype I] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW

theorem actualCWFixedPositiveShiftMarker_naturalLift31 {A B : BoundedCoh R} (f : A ⟶ B) :
    let X := nativeShift31 A 1
    let Y := nativeShift31 B 1
    let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
    let x : (SYup).Hom A B 0 :=
      onH ((CWa).f A B) 0 (Table.degreeZero (nativeWordChainCycle31 k KP f))
    let y : (SYup).Hom X Y 0 :=
      onH ((CWa).f X Y) 0 (Table.degreeZero (nativeWordChainCycle31 k KP f₁))
    let uA : (SYup).Hom X A 1 :=
      actualCWFixedPositiveShiftMarkerLift21 (I:=I) (F:=F) k s hCW A
    let uB : (SYup).Hom Y B 1 :=
      actualCWFixedPositiveShiftMarkerLift21 (I:=I) (F:=F) k s hCW B
    (SYup).comp (zero_add (1:ℤ)) x uA = (SYup).comp (add_zero (1:ℤ)) uB y := by
  let X := nativeShift31 A 1
  let Y := nativeShift31 B 1
  let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
  let x : (WW).Hom A B 0 := Table.degreeZero (nativeWordChainCycle31 k KP f)
  let y : (WW).Hom X Y 0 := Table.degreeZero (nativeWordChainCycle31 k KP f₁)
  let u : (WW).Hom X A 1 := cls ((WW).hom X A) 1 (fixedCWShiftOutWordCycleForArrow31 k A)
  let v : (WW).Hom Y B 1 := cls ((WW).hom Y B) 1 (fixedCWShiftOutWordCycleForArrow31 k B)
  have h : (WW).comp (zero_add (1:ℤ)) x u = (WW).comp (add_zero (1:ℤ)) v y :=
    fixedCWPositiveShiftOut_wordClassNatural31 k f
  change (SYup).comp (zero_add (1:ℤ)) (onH ((CWa).f A B) 0 x) (onH ((CWa).f X A) 1 u) =
    (SYup).comp (add_zero (1:ℤ)) (onH ((CWa).f Y B) 1 v) (onH ((CWa).f X Y) 0 y)
  exact ((CWa).composition (zero_add (1:ℤ)) x u).symm.trans
    ((congrArg (onH ((CWa).f X B) 1) h).trans
      ((CWa).composition (add_zero (1:ℤ)) v y))

#print axioms fixedCWPositiveShiftOut_wordClassNatural31
#print axioms actualCWFixedPositiveShiftMarker_naturalLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
