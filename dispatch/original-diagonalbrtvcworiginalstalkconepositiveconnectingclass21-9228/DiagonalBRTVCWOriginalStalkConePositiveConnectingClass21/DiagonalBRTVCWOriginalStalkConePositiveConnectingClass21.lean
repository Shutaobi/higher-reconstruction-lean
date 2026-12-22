import HigherReconstruction.DiagonalBRTVCWOriginalRawConeSmallTargetConnecting31
import HigherReconstruction.DiagonalBRTVCWOriginalRawConeConnectingTransport31
import HigherReconstruction.DiagonalBRTVCWOriginalStalkConePositiveProjectionClass21
import HigherReconstruction.DiagonalBRTVTableHomLiftGradedOps31

/-! The grade-one connecting class of the same actual small CW Test
is the original positive source projection followed by the same marked
degree-one shift-out. No shifted object or identity lift is reselected. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open StalkBounded
open DiagonalClasses (cls onH)
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGrade_comp31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP
local notation "SY" => actualSYTable31 k (R:=R)
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

private def canonicalCWStalkPositiveShiftCycle21 (A : Coh R) :
    (WW).ZMap (nativeShift31 (object A) 1) (object A) 1 :=
  ⟨zeroWord k KP (nativeShiftOut31 (object A) 1), LinearMap.mem_ker.mpr (by
    change wordD31 k KP 1 (zeroWord k KP (nativeShiftOut31 (object A) 1)) = 0
    rw [zeroWord31_d, nativeShiftOut31_closed]
    exact zeroWord31_zero k KP)⟩

def actualCWStalkPositiveShiftClass21 (A : Coh R) :
    (SY).Hom (nativeShift31 (object A) 1) (object A) 1 :=
  let Y := nativeShift31 (object A) 1
  (liftHGradeEquiv31 ((SY).hom Y (object A)) 1).symm
    (onH ((CWa).f Y (object A)) 1 (cls ((WW).hom Y (object A)) 1
      (canonicalCWStalkPositiveShiftCycle21 k A)))

theorem actualCWSmallStalkConeConnecting_viaPositiveTheta21 {A B : Coh R}
    (g : A.M →ₗ[R] B.M) :
    let f : object A ⟶ object B := StalkComplex.morphism (M:=A) (N:=B) g
    let X : BoundedCoh R := ordinaryStalkCone31 g
    let Y : BoundedCoh R := nativeShift31 (object A) 1
    let p : X ⟶ Y := ordinaryStalkConePositiveSourceProjection21 g
    let t : (SY).Test (object A) (object B) X := actualCWSmallRawConeTest31 k s hCW f
    let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW f
    let δ : (SY).Hom X (object A) 1 :=
      actualNativeTestConnectingClass31 (L:=(SY)) (X:=object A) (Y:=object B) (Z:=X) t ht
    let a : (SY).Hom X Y 0 := (Th).map p
    let u : (SY).Hom Y (object A) 1 := actualCWStalkPositiveShiftClass21 k s hCW A
    δ = (SY).comp (U:=X) (V:=Y) (W:=object A) (add_zero (1:ℤ)) u a := by
  let f : object A ⟶ object B := StalkComplex.morphism (M:=A) (N:=B) g
  let X := ordinaryStalkCone31 g
  let Y := nativeShift31 (object A) 1
  let p : X ⟶ Y := ordinaryStalkConePositiveSourceProjection21 g
  let a : (SY).Hom X Y 0 := (Th).map p
  let u : (SY).Hom Y (object A) 1 := actualCWStalkPositiveShiftClass21 k s hCW A
  let v : (SYup).Hom Y (object A) 1 :=
    onH ((CWa).f Y (object A)) 1 (cls ((WW).hom Y (object A)) 1
      (canonicalCWStalkPositiveShiftCycle21 k A))
  let b : (SYup).Hom X Y 0 :=
    onH ((CWa).f X Y) 0 (Table.degreeZero (nativeWordChainCycle31 k KP p))
  let w : (WW).Test (object A) (object B) X := nativeWordRawChainConeTest31 k KP f
  let hw : w.represents := nativeWordRawChainConeTest_represents31 k KP f
  let c : (SYup).Hom X (object A) 1 :=
    onH ((CWa).f X (object A)) 1
      (actualNativeTestConnectingClass31 (L:=(WW)) (X:=object A) (Y:=object B) (Z:=X) w hw)
  let t : (SY).Test (object A) (object B) X := actualCWSmallRawConeTest31 k s hCW f
  let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW f
  let δ : (SY).Hom X (object A) 1 :=
    actualNativeTestConnectingClass31 (L:=(SY)) (X:=object A) (Y:=object B) (Z:=X) t ht
  let E := liftHGradeEquiv31 ((SY).hom X (object A)) 1
  let E₀ := liftHGradeEquiv31 ((SY).hom X Y) 0
  let U := liftHGradeEquiv31 ((SY).hom Y (object A)) 1
  have hδ : E δ = c := actualCWSmallRawConeConnecting_liftGrade31 k s hCW f
  have hc : c = (SYup).comp (add_zero (1:ℤ)) v b :=
    actualCanonicalCWRawConeConnecting_viaShiftProjection31 k s hCW f
  have hp : b = E₀ a := actualCWStalkConePositiveProjection_liftTheta21 k s hCW g
  have hu : U u = v := U.apply_symm_apply v
  have hm : E ((SY).comp (add_zero (1:ℤ)) u a) = (SYup).comp (add_zero (1:ℤ)) v (E₀ a) :=
    (liftHGrade_comp31 (SY) (add_zero (1:ℤ)) u a).trans
      (congrArg (fun z : (SYup).Hom Y (object A) 1 =>
        (SYup).comp (add_zero (1:ℤ)) z (E₀ a)) hu)
  exact E.injective (hδ.trans (hc.trans
    ((congrArg (fun z : (SYup).Hom X Y 0 => (SYup).comp (add_zero (1:ℤ)) v z) hp).trans hm.symm)))

#print axioms actualCWStalkPositiveShiftClass21
#print axioms actualCWSmallStalkConeConnecting_viaPositiveTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
