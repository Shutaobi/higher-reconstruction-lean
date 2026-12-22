import HigherReconstruction.DiagonalBRTVLiteralFixedStableHeadActualTheta21
import HigherReconstruction.DiagonalBRTVCWFixedPositiveShiftMarkerNaturality31
import HigherReconstruction.DiagonalBRTVCWNativeWordChainLiftTheta31
import HigherReconstruction.DiagonalBRTVCWFixedPositiveShiftMarkerRetraction21

/-! Agreement of the shifted first arrows of the same fixed ordinary
 comparison. The equality uses the actual positive CW marker and its
 own left inverse on the original target shift; no geometric
 suspension functor or distinguished triangle is selected. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31
open DiagonalClasses (onH)
open TableHomLift31 (liftTable liftHGradeEquiv31)

universe u
variable (k : Type u) [Field k] {R I : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable [Fintype I] {F : P k I} (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
variable {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
local notation "HeadCoh" => s.entryCok Q.down
local notation "TargetCoh" => s.entryCok T.down
local notation "A₀" => object HeadCoh
local notation "B₀" => object TargetCoh
local notation "Sy" => actualSYTable31 k (R:=R)
local notation "SYup" => liftTable (actualSYTable31 k (R:=R))
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "KP" => nativePerfectK31 R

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
  let X := nativeShift31 A₀ 1
  let Y := nativeShift31 B₀ 1
  let G := (Th)
  let L := (SYup)
  let cwArrow := nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
  let f : A₀ ⟶ B₀ := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=TargetCoh) g
  let fₐ : A₀ ⟶ B₀ := SYStalk.StalkComplex.morphism (M:=HeadCoh) (N:=TargetCoh)
    (s.onLiteralClosedCoker31 a)
  let sh (x : A₀ ⟶ B₀) : X ⟶ Y := nativeShiftChain31 (A:=A₀) (B:=B₀) x 1
  let u : L.Hom X A₀ 1 := actualCWFixedPositiveShiftMarkerLift21 (I:=I) (F:=F) k s hCW A₀
  let v : L.Hom Y B₀ 1 := actualCWFixedPositiveShiftMarkerLift21 (I:=I) (F:=F) k s hCW B₀
  let r : L.Hom B₀ Y (-1) := actualCWFixedPositiveShiftRetractionLift21 (I:=I) (F:=F) k s hCW B₀
  let headImage (x : A₀ ⟶ B₀) : L.Hom A₀ B₀ 0 :=
    liftHGradeEquiv31 ((Sy).hom A₀ B₀) 0 (G.map x)
  let shiftedImage (x : A₀ ⟶ B₀) : L.Hom X Y 0 :=
    liftHGradeEquiv31 ((Sy).hom X Y) 0 (G.map (sh x))
  have hNat (x : A₀ ⟶ B₀) :
      L.comp (zero_add (1:ℤ)) (headImage x) u = L.comp (add_zero (1:ℤ)) v (shiftedImage x) := by
    let z : L.Hom A₀ B₀ 0 := onH (cwArrow.f A₀ B₀) 0 (Table.degreeZero (nativeWordChainCycle31 k KP x))
    let w : L.Hom X Y 0 := onH (cwArrow.f X Y) 0 (Table.degreeZero (nativeWordChainCycle31 k KP (sh x)))
    have hz : z = headImage x := actualCWNativeWordChain_liftTheta31 k s hCW x
    have hw : w = shiftedImage x := actualCWNativeWordChain_liftTheta31 k s hCW (sh x)
    calc
      _ = L.comp (zero_add (1:ℤ)) z u :=
        congrArg (fun t : L.Hom A₀ B₀ 0 => L.comp (zero_add (1:ℤ)) t u) hz.symm
      _ = L.comp (add_zero (1:ℤ)) v w := actualCWFixedPositiveShiftMarker_naturalLift31 k s hCW x
      _ = _ := congrArg (fun t : L.Hom X Y 0 => L.comp (add_zero (1:ℤ)) v t) hw
  have hHead : G.map f = G.map fₐ := literalFixedStableHead_actualTheta_eq21 s a g d hd
  have hRead : headImage f = headImage fₐ := congrArg (liftHGradeEquiv31 ((Sy).hom A₀ B₀) 0) hHead
  have hAfter : L.comp (add_zero (1:ℤ)) v (shiftedImage f) = L.comp (add_zero (1:ℤ)) v (shiftedImage fₐ) :=
    (hNat f).symm.trans
      ((congrArg (fun t : L.Hom A₀ B₀ 0 => L.comp (zero_add (1:ℤ)) t u) hRead).trans (hNat fₐ))
  have hr : L.comp (neg_add_cancel (1:ℤ)) r v = L.ident Y :=
    actualCWFixedPositiveShiftRetraction_leftLift21 k s hCW B₀
  have cancelHere (t : L.Hom X Y 0) :
      L.comp (neg_add_cancel (1:ℤ)) r (L.comp (add_zero (1:ℤ)) v t) = t := by
    calc
      _ = L.comp (zero_add (0:ℤ)) (L.comp (neg_add_cancel (1:ℤ)) r v) t :=
        (L.reassocH (neg_add_cancel (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ))
          (neg_add_cancel (1:ℤ)) r v t).symm
      _ = L.comp (zero_add (0:ℤ)) (L.ident Y) t :=
        congrArg (fun p : L.Hom Y Y 0 => L.comp (zero_add (0:ℤ)) p t) hr
      _ = _ := (Table.unitH t).1
  have hBoth : shiftedImage f = shiftedImage fₐ :=
    (cancelHere (shiftedImage f)).symm.trans
      ((congrArg (fun q : L.Hom X B₀ 1 => L.comp (neg_add_cancel (1:ℤ)) r q) hAfter).trans
        (cancelHere (shiftedImage fₐ)))
  exact (liftHGradeEquiv31 ((Sy).hom X Y) 0).injective hBoth

#print axioms literalFixedStableHead_shiftOne_actualTheta_eq21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
