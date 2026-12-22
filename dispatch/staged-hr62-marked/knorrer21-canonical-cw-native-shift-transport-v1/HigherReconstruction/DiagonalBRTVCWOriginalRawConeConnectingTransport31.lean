import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVNativeWordShifts31
import HigherReconstruction.DiagonalBRTVNativeWordRawChainConeConnecting31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceOutViaShift31

/-! Transport the actual raw-cone connecting class through the
same canonical CW dg arrow. The first factor on the right is the
specified degree-one shift-out; the second is the exact degree-zero
positive cone source projection, not a morphism picked from H⁰ fullness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open TableHomLift31 (liftTable)
open DiagonalClasses (cls onH)

universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {f : P k I}
variable (s : Fibre k R f) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW

private def canonicalCWWordConePositiveShiftCycle31 (A : BoundedCoh R) :
    (WW).ZMap (nativeShift31 A 1) A 1 :=
  ⟨zeroWord k KP (nativeShiftOut31 A 1), LinearMap.mem_ker.mpr (by
    change wordD31 k KP 1 (zeroWord k KP (nativeShiftOut31 A 1)) = 0
    rw [zeroWord31_d, nativeShiftOut31_closed]
    exact zeroWord31_zero k KP)⟩

theorem actualCanonicalCWRawConeConnecting_viaShiftProjection31
    {A B : BoundedCoh R} (g : A ⟶ B) :
    let X := chainCone31 g
    let Y := nativeShift31 A 1
    let p := nativeWordChainCycle31 k KP (actualNativeChainConeSourceProjection31 g)
    let u := canonicalCWWordConePositiveShiftCycle31 k A
    onH ((CWa).f X A) (0+1)
        (actualNativeTestConnectingClass31
          (nativeWordRawChainConeTest31 k KP g) (nativeWordRawChainConeTest_represents31 k KP g)) =
      (SYup).comp (add_zero (1:ℤ))
        (onH ((CWa).f Y A) 1 (cls ((WW).hom Y A) 1 u))
        (onH ((CWa).f X Y) 0 (Table.degreeZero p)) := by
  let X := chainCone31 g
  let Y := nativeShift31 A 1
  let pp := actualNativeChainConeSourceProjection31 g
  let p := nativeWordChainCycle31 k KP pp
  let u := canonicalCWWordConePositiveShiftCycle31 k A
  let w := nativeWordRawChainConeSourceCycle31 k KP g
  have hc : (WW).comp (add_zero (1:ℤ)) (cls ((WW).hom Y A) 1 u) (Table.degreeZero p) =
      cls ((WW).hom X A) (0+1) w := by
    refine ((WW).comp_cls (add_zero (1:ℤ)) u p).trans ?_
    apply congrArg (cls ((WW).hom X A) 1)
    apply Subtype.ext
    change (WW).m (add_zero (1:ℤ)) (zeroWord k KP (nativeShiftOut31 A 1))
      (nativeWordChainCycle31 k KP pp).val = (nativeWordRawChainConeSourceCycle31 k KP g).val
    rw [nativeWordChainCycle_val31, nativeWordRawChainConeSourceCycle_val31]
    let z := ofChain (A:=A) (B:=B) g
    change (WW).m (add_zero (1:ℤ)) (zeroWord k KP (nativeShiftOut31 A 1))
      (zeroWord k KP (ofChain (A:=X) (B:=Y) pp).val) =
        zeroWord k KP (NativeCone31.sourceOut z.val z.property)
    rw [nativeWord_m_zeroWords31, regrade_refl_word]
    exact congrArg (zeroWord k KP) (actualNativeChainConeSourceOut_viaShiftProjection31 g)
  calc
    _ = onH ((CWa).f X A) 1 (cls ((WW).hom X A) (0+1) w) :=
      congrArg (onH ((CWa).f X A) 1) (nativeWordRawChainConeConnecting_class31 k KP g)
    _ = onH ((CWa).f X A) 1
          ((WW).comp (add_zero (1:ℤ)) (cls ((WW).hom Y A) 1 u) (Table.degreeZero p)) :=
      congrArg (onH ((CWa).f X A) 1) hc.symm
    _ = _ := (CWa).composition (add_zero (1:ℤ)) (cls ((WW).hom Y A) 1 u) (Table.degreeZero p)

#print axioms actualCanonicalCWRawConeConnecting_viaShiftProjection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
