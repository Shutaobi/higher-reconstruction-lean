import HigherReconstruction.DiagonalBRTVLiteralFixedStableHeadActualTheta21
import HigherReconstruction.DiagonalBRTVCWFixedPositiveShiftMarkerNaturality31
import HigherReconstruction.DiagonalBRTVCWNativeWordChainLiftTheta31
import HigherReconstruction.DiagonalBRTVCWFixedPositiveShiftMarkerRetraction21

/-! Agreement after shifting the two original ordinary first arrows.
Separate the positive CW square, its signed cancellation, and the
application to the two literal Coker maps. The maps and the marker are
the same as before; there is no geometric suspension or Dist input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31
open DiagonalClasses (onH)
open TableHomLift31 (liftTable liftHGradeEquiv31)

universe u v w

private theorem shiftOneFixedMarkerPost_cancel21
    {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S) {X Y B : S}
    (uB : L.Hom Y B 1) (rB : L.Hom B Y (-1))
    (h : L.comp (neg_add_cancel (1:ℤ)) rB uB = L.ident Y)
    {x y : L.Hom X Y 0}
    (e : L.comp (add_zero (1:ℤ)) uB x = L.comp (add_zero (1:ℤ)) uB y) :
    x = y := by
  have kill (t : L.Hom X Y 0) :
      L.comp (neg_add_cancel (1:ℤ)) rB (L.comp (add_zero (1:ℤ)) uB t) = t := by
    calc
      _ = L.comp (zero_add (0:ℤ)) (L.comp (neg_add_cancel (1:ℤ)) rB uB) t :=
        (L.reassocH (neg_add_cancel (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ))
          (neg_add_cancel (1:ℤ)) rB uB t).symm
      _ = L.comp (zero_add (0:ℤ)) (L.ident Y) t :=
        congrArg (fun a : L.Hom Y Y 0 => L.comp (zero_add (0:ℤ)) a t) h
      _ = _ := (L.unitH t).1
  exact (kill x).symm.trans
    ((congrArg (fun a : L.Hom X B 1 => L.comp (neg_add_cancel (1:ℤ)) rB a) e).trans (kill y))

variable (k : Type u) [Field k] {R I : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable [Fintype I] {F : P k I} (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "Sy" => actualSYTable31 k (R:=R)
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "KP" => nativePerfectK31 R

private theorem fixedCWActualThetaShiftOne_arrowSquare21 {A B : BoundedCoh R} (f : A ⟶ B) :
    let X := nativeShift31 A 1
    let Y := nativeShift31 B 1
    let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
    let x := liftHGradeEquiv31 ((Sy).hom A B) 0 ((Th).map f)
    let y := liftHGradeEquiv31 ((Sy).hom X Y) 0 ((Th).map f₁)
    let uA := actualCWFixedPositiveShiftMarkerLift21 k s hCW A
    let uB := actualCWFixedPositiveShiftMarkerLift21 k s hCW B
    (SYup).comp (zero_add (1:ℤ)) x uA = (SYup).comp (add_zero (1:ℤ)) uB y := by
  let L := (SYup)
  let X := nativeShift31 A 1
  let Y := nativeShift31 B 1
  let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
  let cwArrow := nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
  let uA : L.Hom X A 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A
  let uB : L.Hom Y B 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW B
  let x : L.Hom A B 0 := liftHGradeEquiv31 ((Sy).hom A B) 0 ((Th).map f)
  let y : L.Hom X Y 0 := liftHGradeEquiv31 ((Sy).hom X Y) 0 ((Th).map f₁)
  let z : L.Hom A B 0 := onH (cwArrow.f A B) 0 (Table.degreeZero (nativeWordChainCycle31 k KP f))
  let w₁ : L.Hom X Y 0 := onH (cwArrow.f X Y) 0 (Table.degreeZero (nativeWordChainCycle31 k KP f₁))
  have hz : z = x := actualCWNativeWordChain_liftTheta31 k s hCW f
  have hw : w₁ = y := actualCWNativeWordChain_liftTheta31 k s hCW f₁
  have hRaw : L.comp (zero_add (1:ℤ)) z uA = L.comp (add_zero (1:ℤ)) uB w₁ :=
    actualCWFixedPositiveShiftMarker_naturalLift31 k s hCW f
  exact (congrArg (fun t : L.Hom A B 0 => L.comp (zero_add (1:ℤ)) t uA) hz.symm).trans
    (hRaw.trans (congrArg (fun t : L.Hom X Y 0 => L.comp (add_zero (1:ℤ)) uB t) hw))

include s hCW in
private theorem fixedCWActualThetaShiftOne_of_headEq21 {A B : BoundedCoh R} {f f' : A ⟶ B}
    (h : (Th).map f = (Th).map f') :
    let X := nativeShift31 A 1
    let Y := nativeShift31 B 1
    let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
    let f₁' : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f' 1
    (Th).map f₁ = (Th).map f₁' := by
  let L := (SYup)
  let X := nativeShift31 A 1
  let Y := nativeShift31 B 1
  let f₁ : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f 1
  let f₁' : X ⟶ Y := nativeShiftChain31 (A:=A) (B:=B) f' 1
  let E₀ := liftHGradeEquiv31 ((Sy).hom A B) 0
  let E₁ := liftHGradeEquiv31 ((Sy).hom X Y) 0
  let uA : L.Hom X A 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A
  let uB : L.Hom Y B 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW B
  let rB : L.Hom B Y (-1) := actualCWFixedPositiveShiftRetractionLift21 k s hCW B
  let x : L.Hom A B 0 := E₀ ((Th).map f)
  let x' : L.Hom A B 0 := E₀ ((Th).map f')
  let y : L.Hom X Y 0 := E₁ ((Th).map f₁)
  let y' : L.Hom X Y 0 := E₁ ((Th).map f₁')
  have hs : L.comp (zero_add (1:ℤ)) x uA = L.comp (add_zero (1:ℤ)) uB y :=
    fixedCWActualThetaShiftOne_arrowSquare21 k s hCW f
  have hs' : L.comp (zero_add (1:ℤ)) x' uA = L.comp (add_zero (1:ℤ)) uB y' :=
    fixedCWActualThetaShiftOne_arrowSquare21 k s hCW f'
  have hx : x = x' := congrArg (fun a : (Sy).Hom A B 0 => E₀ a) h
  have hEq : L.comp (add_zero (1:ℤ)) uB y = L.comp (add_zero (1:ℤ)) uB y' :=
    hs.symm.trans ((congrArg (fun z : L.Hom A B 0 => L.comp (zero_add (1:ℤ)) z uA) hx).trans hs')
  have hr : L.comp (neg_add_cancel (1:ℤ)) rB uB = L.ident Y :=
    actualCWFixedPositiveShiftRetraction_leftLift21 k s hCW B
  have hy : y = y' := shiftOneFixedMarkerPost_cancel21 L uB rB hr hEq
  exact E₁.injective hy

variable {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
local notation "HeadCoh" => s.entryCok Q.down
local notation "TargetCoh" => s.entryCok T.down
local notation "A₀" => object HeadCoh
local notation "B₀" => object TargetCoh

include hCW in
theorem literalFixedStableHead_shiftOne_actualTheta_eq21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (g : (HeadCoh).M →ₗ[R] (TargetCoh).M)
    (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (TargetCoh).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down)) :
    let G := (Th)
    let X := nativeShift31 A₀ 1
    let Y := nativeShift31 B₀ 1
    let f : A₀ ⟶ B₀ := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=TargetCoh) g
    let fₐ : A₀ ⟶ B₀ := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=TargetCoh)
      (s.onLiteralClosedCoker31 a)
    let v : X ⟶ Y := nativeShiftChain31 (A:=A₀) (B:=B₀) f 1
    let vₐ : X ⟶ Y := nativeShiftChain31 (A:=A₀) (B:=B₀) fₐ 1
    G.map v = G.map vₐ := by
  let f : A₀ ⟶ B₀ := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=TargetCoh) g
  let fₐ : A₀ ⟶ B₀ := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=TargetCoh)
    (s.onLiteralClosedCoker31 a)
  have h : (Th).map f = (Th).map fₐ := literalFixedStableHead_actualTheta_eq21 s a g d hd
  exact fixedCWActualThetaShiftOne_of_headEq21 k s hCW h

#print axioms literalFixedStableHead_shiftOne_actualTheta_eq21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
