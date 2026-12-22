import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaRightPositive21
import HigherReconstruction.DiagonalBRTVCWOriginalStalkConePositiveProjectionClass21
import HigherReconstruction.DiagonalBRTVCWOriginalRawConeConnectingTransport31
import HigherReconstruction.DiagonalBRTVCWOriginalRawConeSmallTargetConnecting31
import HigherReconstruction.DiagonalBRTVTableHomLiftGradedOps31
import HigherReconstruction.DiagonalEnhancementHom

/-! Same supplied W, same positive shift-out and actual small cone Test.
This proof stays entirely in the literal Hom lift of the original SY
table. The fixed right square and graded lift composition remove the
intermediate degree-zero factor. No descent of a grade-one product,
geometric Dist, or other cone has been used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31
open DiagonalClasses (cls onH)
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGrade_comp31)
universe u v w

private theorem fixedLiftedRightMarkerAssoc21
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
    {C W Y A : O}
    (a : L.Hom C W 0) (b : L.Hom W Y 0) (q : L.Hom C Y 0)
    (z : (liftTable L).Hom Y A 1) (h : L.comp (zero_add (0:ℤ)) b a = q) :
    let a' : (liftTable L).Hom C W 0 := liftHGradeEquiv31 (L.hom C W) 0 a
    let b' : (liftTable L).Hom W Y 0 := liftHGradeEquiv31 (L.hom W Y) 0 b
    let q' : (liftTable L).Hom C Y 0 := liftHGradeEquiv31 (L.hom C Y) 0 q
    (liftTable L).comp (add_zero (1:ℤ))
      ((liftTable L).comp (add_zero (1:ℤ)) z b') a' =
      (liftTable L).comp (add_zero (1:ℤ)) z q' := by
  let M := liftTable L
  let a' : M.Hom C W 0 := liftHGradeEquiv31 (L.hom C W) 0 a
  let b' : M.Hom W Y 0 := liftHGradeEquiv31 (L.hom W Y) 0 b
  let q' : M.Hom C Y 0 := liftHGradeEquiv31 (L.hom C Y) 0 q
  have h' : M.comp (zero_add (0:ℤ)) b' a' = q' :=
    (liftHGrade_comp31 L (zero_add (0:ℤ)) b a).symm.trans
      (congrArg (liftHGradeEquiv31 (L.hom C Y) 0) h)
  exact (M.reassocH (add_zero (1:ℤ)) (add_zero (1:ℤ)) (zero_add (0:ℤ))
    (add_zero (1:ℤ)) z b' a').trans
      (congrArg (fun j : M.Hom C Y 0 => M.comp (add_zero (1:ℤ)) z j) h')

variable (k : Type u) {R I : Type u} [CommRing R] [IsLocalRing R]
  [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "WW" => nativeWordTable31 k KP
local notation "SY" => actualSYTable31 k (R:=R)
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

private def fixedPositiveWordShiftCycle21 (A : BoundedCoh R) :
    (WW).ZMap (nativeShift31 A 1) A 1 :=
  ⟨zeroWord k KP (nativeShiftOut31 A 1), LinearMap.mem_ker.mpr (by
    change wordD31 k KP 1 (zeroWord k KP (nativeShiftOut31 A 1)) = 0
    rw [zeroWord31_d, nativeShiftOut31_closed]
    exact zeroWord31_zero k KP)⟩

def actualCWFixedPositiveShiftMarkerLift21 (A : BoundedCoh R) :
    (SYup).Hom (nativeShift31 A 1) A 1 :=
  let Y := nativeShift31 A 1
  onH ((CWa).f Y A) 1 (cls ((WW).hom Y A) 1 (fixedPositiveWordShiftCycle21 k A))

private def actualCWFixedRawPositiveProjectionLift21 {A B : BoundedCoh R} (g : A ⟶ B) :
    (SYup).Hom (chainCone31 g) (nativeShift31 A 1) 0 :=
  let p := actualNativeChainConeSourceProjection31 g
  onH ((CWa).f (chainCone31 g) (nativeShift31 A 1)) 0
    (Table.degreeZero (nativeWordChainCycle31 k KP p))

def actualCWSmallFixedConeConnectingLift21 {A B : BoundedCoh R} (g : A ⟶ B) :
    (SYup).Hom (chainCone31 g) A 1 :=
  let X := chainCone31 g
  let t : (SY).Test A B X := actualCWSmallRawConeTest31 k s hCW g
  let ht : t.represents := actualCWSmallRawConeTest_represents31 k s hCW g
  let δ : (SY).Hom X A 1 :=
    actualNativeTestConnectingClass31 (L:=(SY)) (X:=A) (Y:=B) (Z:=X) t ht
  liftHGradeEquiv31 ((SY).hom X A) 1 δ

private theorem fixedRawConeConnectingPositiveLift21 {A B : BoundedCoh R} (g : A ⟶ B) :
    let X := chainCone31 g
    let u : (SYup).Hom (nativeShift31 A 1) A 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A
    let b : (SYup).Hom X (nativeShift31 A 1) 0 := actualCWFixedRawPositiveProjectionLift21 k s hCW g
    let δ : (SYup).Hom X A 1 := actualCWSmallFixedConeConnectingLift21 k s hCW g
    (SYup).comp (add_zero (1:ℤ)) u b = δ := by
  let X := chainCone31 g
  let Y := nativeShift31 A 1
  let u : (SYup).Hom Y A 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A
  let b : (SYup).Hom X Y 0 := actualCWFixedRawPositiveProjectionLift21 k s hCW g
  let δ : (SYup).Hom X A 1 := actualCWSmallFixedConeConnectingLift21 k s hCW g
  let t : (WW).Test A B X := nativeWordRawChainConeTest31 k KP g
  let ht : t.represents := nativeWordRawChainConeTest_represents31 k KP g
  let c : (SYup).Hom X A 1 := onH ((CWa).f X A) 1
    (actualNativeTestConnectingClass31 (L:=(WW)) (X:=A) (Y:=B) (Z:=X) t ht)
  have hc : c = (SYup).comp (add_zero (1:ℤ)) u b :=
    actualCanonicalCWRawConeConnecting_viaShiftProjection31 k s hCW g
  have hd : δ = c := actualCWSmallRawConeConnecting_liftGrade31 k s hCW g
  exact hc.symm.trans hd.symm

private theorem fixedStalkConeConnectingPositiveLift21 {A B : Coh R} (g : A.M →ₗ[R] B.M) :
    let f : object A ⟶ object B := SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
    let X : BoundedCoh R := ordinaryStalkCone31 g
    let Y : BoundedCoh R := nativeShift31 (object A) 1
    let p : X ⟶ Y := ordinaryStalkConePositiveSourceProjection21 g
    let q : (SY).Hom X Y 0 := (Th).map p
    let u : (SYup).Hom Y (object A) 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW (object A)
    (SYup).comp (add_zero (1:ℤ)) u (liftHGradeEquiv31 ((SY).hom X Y) 0 q) =
      actualCWSmallFixedConeConnectingLift21 k s hCW f := by
  let f : object A ⟶ object B := SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
  let X : BoundedCoh R := ordinaryStalkCone31 g
  let Y : BoundedCoh R := nativeShift31 (object A) 1
  let p : X ⟶ Y := ordinaryStalkConePositiveSourceProjection21 g
  let q : (SY).Hom X Y 0 := (Th).map p
  let b : (SYup).Hom X Y 0 := actualCWFixedRawPositiveProjectionLift21 k s hCW f
  let u : (SYup).Hom Y (object A) 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW (object A)
  have hb : b = liftHGradeEquiv31 ((SY).hom X Y) 0 q :=
    actualCWStalkConePositiveProjection_liftTheta21 k s hCW g
  exact (congrArg (fun x : (SYup).Hom X Y 0 => (SYup).comp (add_zero (1:ℤ)) u x) hb.symm).trans
    (fixedRawConeConnectingPositiveLift21 k s hCW f)

variable {Q T : Z2.Label F} (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)

local notation "A₀" => object (s.entryCok Q.down)
local notation "B₀" => object (s.entryCok T.down)
local notation "W₀" => object W
local notation "S₀" => object S'
local notation "C₀" => ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
local notation "A₁" => nativeShift31 A₀ 1

theorem literalFixedStableRows_actualThetaConnectingPositiveLifted21 [Module.Projective R J'.M] :
    let G := (Th)
    let f : A₀ ⟶ B₀ :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
    let a : (SY).Hom C₀ W₀ 0 := d.1.hom
    let b : (SY).Hom W₀ A₁ 0 := G.map p ≫ d.2.hom
    let aUp : (SYup).Hom C₀ W₀ 0 := liftHGradeEquiv31 ((SY).hom C₀ W₀) 0 a
    let bUp : (SYup).Hom W₀ A₁ 0 := liftHGradeEquiv31 ((SY).hom W₀ A₁) 0 b
    let u : (SYup).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A₀
    let δ : (SYup).Hom C₀ A₀ 1 := actualCWSmallFixedConeConnectingLift21 k s hCW f
    (SYup).comp (add_zero (1:ℤ)) ((SYup).comp (add_zero (1:ℤ)) u bUp) aUp = δ := by
  let p : W₀ ⟶ S₀ := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let q : C₀ ⟶ A₁ :=
    ordinaryStalkConePositiveSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g
  let d := literalFixedStableRowsActualThetaIsoPair21 s J' W S' top bot g b' hl hr
  let a : (SY).Hom C₀ W₀ 0 := d.1.hom
  let b : (SY).Hom W₀ A₁ 0 := (Th).map p ≫ d.2.hom
  let q₀ : (SY).Hom C₀ A₁ 0 := (Th).map q
  let u : (SYup).Hom A₁ A₀ 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A₀
  have hq : (SY).comp (zero_add (0:ℤ)) b a = q₀ :=
    literalFixedStableRows_actualThetaRightPositive21 s J' W S' top bot g b' hl hr
  exact (fixedLiftedRightMarkerAssoc21 (SY) a b q₀ u hq).trans
    (fixedStalkConeConnectingPositiveLift21 k s hCW g)

#print axioms actualCWFixedPositiveShiftMarkerLift21
#print axioms actualCWSmallFixedConeConnectingLift21
#print axioms literalFixedStableRows_actualThetaConnectingPositiveLifted21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
