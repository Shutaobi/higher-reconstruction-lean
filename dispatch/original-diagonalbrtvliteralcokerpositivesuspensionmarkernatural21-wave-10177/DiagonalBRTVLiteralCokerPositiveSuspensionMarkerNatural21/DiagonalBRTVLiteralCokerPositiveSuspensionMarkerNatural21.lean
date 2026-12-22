import HigherReconstruction.DiagonalBRTVCWFixedPositiveShiftMarkerNaturalitySmall31
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowPositiveThetaNatural21

/-! The canonical grade-one Coker marker is natural on the literal
original closed maps. The ordinary signed-suspension square and the
actual positive CW shift square are pasted on their original objects.
This does not install a supplied geometric Γ or any Dist. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
universe u v w

private theorem pasteLiteralCokerΓOneSquare21
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
    {S T X Y A B : O}
    (p : L.Hom S X 0) (q : L.Hom T Y 0)
    (g : L.Hom A B 0) (g₁ : L.Hom X Y 0) (gSig : L.Hom S T 0)
    (u : L.Hom X A 1) (v : L.Hom Y B 1)
    (hu : L.comp (zero_add (1:ℤ)) g u = L.comp (add_zero (1:ℤ)) v g₁)
    (hp : L.comp (zero_add (0:ℤ)) q gSig = L.comp (zero_add (0:ℤ)) g₁ p) :
    L.comp (zero_add (1:ℤ)) g (L.comp (add_zero (1:ℤ)) u p) =
      L.comp (add_zero (1:ℤ)) (L.comp (add_zero (1:ℤ)) v q) gSig := by
  calc
    _ = L.comp (add_zero (1:ℤ)) (L.comp (zero_add (1:ℤ)) g u) p :=
      (L.reassocH (zero_add (1:ℤ)) (add_zero (1:ℤ)) (add_zero (1:ℤ))
        (zero_add (1:ℤ)) g u p).symm
    _ = L.comp (add_zero (1:ℤ)) (L.comp (add_zero (1:ℤ)) v g₁) p :=
      congrArg (fun z : L.Hom X B 1 => L.comp (add_zero (1:ℤ)) z p) hu
    _ = L.comp (add_zero (1:ℤ)) v (L.comp (zero_add (0:ℤ)) g₁ p) :=
      L.reassocH (add_zero (1:ℤ)) (add_zero (1:ℤ)) (zero_add (0:ℤ))
        (add_zero (1:ℤ)) v g₁ p
    _ = L.comp (add_zero (1:ℤ)) v (L.comp (zero_add (0:ℤ)) q gSig) :=
      congrArg (fun z : L.Hom S Y 0 => L.comp (add_zero (1:ℤ)) v z) hp.symm
    _ = _ :=
      (L.reassocH (add_zero (1:ℤ)) (add_zero (1:ℤ)) (zero_add (0:ℤ))
        (add_zero (1:ℤ)) v q gSig).symm

variable {k R I : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [Fintype I] {F : P k I} (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
local notation "Sma" => actualSYTable31 k (R:=R)
local notation "Tha" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

private abbrev literalCokerMarkerStalk21 (Q : Z2.Label F) : BoundedCoh R :=
  object (s.entryCok Q.down)

private abbrev literalCokerMarkerQuotStalk21 (Q : Z2.Label F) : BoundedCoh R :=
  object (s.entryCok (Factor.literalSuspendFactor31 Q.down))

def literalCokerPositiveSuspensionMarker21
    (Q : Z2.Label F) (aAff : Affine F) :
    (Sma).Hom (literalCokerMarkerQuotStalk21 s Q) (literalCokerMarkerStalk21 s Q) 1 := by
  let A : BoundedCoh R := literalCokerMarkerStalk21 s Q
  let S : BoundedCoh R := literalCokerMarkerQuotStalk21 s Q
  let X : BoundedCoh R := nativeShift31 A 1
  let u : (Sma).Hom X A 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A
  let p : (Sma).Hom S X 0 := (literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff).hom
  exact (Sma).comp (add_zero (1:ℤ)) u p

private abbrev literalCokerMarkerWordTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "Lme" => literalCokerMarkerWordTable21 F

private def literalCokerMarkerEvenArrow21 {Q T : Z2.Label F} (a : (Lme).ZMap Q T 0) :
    literalCokerMarkerStalk21 s Q ⟶ literalCokerMarkerStalk21 s T :=
  SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
    (s.onLiteralClosedCoker31 a)

private def literalCokerMarkerNatLeft21 {Q T : Z2.Label F} (aAff : Affine F)
    (a : (Lme).ZMap Q T 0) :
    (Sma).Hom (literalCokerMarkerQuotStalk21 s Q) (literalCokerMarkerStalk21 s T) 1 :=
  (Sma).comp (zero_add (1:ℤ)) ((Tha).map (literalCokerMarkerEvenArrow21 s a))
    (literalCokerPositiveSuspensionMarker21 s hCW Q aAff)

private def literalCokerMarkerNatRight21 {Q T : Z2.Label F} (aAff : Affine F)
    (a : (Lme).ZMap Q T 0) :
    (Sma).Hom (literalCokerMarkerQuotStalk21 s Q) (literalCokerMarkerStalk21 s T) 1 :=
  (Sma).comp (add_zero (1:ℤ)) (literalCokerPositiveSuspensionMarker21 s hCW T aAff)
    ((Tha).map (literalSignedShiftRowQuotientStalkMap21 s a))

theorem literalCokerPositiveSuspensionMarker_natural21
    {Q T : Z2.Label F} (aAff : Affine F) (a : (Lme).ZMap Q T 0) :
    literalCokerMarkerNatLeft21 s hCW aAff a = literalCokerMarkerNatRight21 s hCW aAff a := by
  let A : BoundedCoh R := literalCokerMarkerStalk21 s Q
  let B : BoundedCoh R := literalCokerMarkerStalk21 s T
  let S : BoundedCoh R := literalCokerMarkerQuotStalk21 s Q
  let U : BoundedCoh R := literalCokerMarkerQuotStalk21 s T
  let X : BoundedCoh R := nativeShift31 A 1
  let Y : BoundedCoh R := nativeShift31 B 1
  let g : A ⟶ B := literalCokerMarkerEvenArrow21 s a
  let g₁ : X ⟶ Y := literalSignedShiftRowStalkMapOne21 s a
  let w : S ⟶ U := literalSignedShiftRowQuotientStalkMap21 s a
  let x : (Sma).Hom A B 0 := (Tha).map g
  let y : (Sma).Hom X Y 0 := (Tha).map g₁
  let z : (Sma).Hom S U 0 := (Tha).map w
  let u : (Sma).Hom X A 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW A
  let v : (Sma).Hom Y B 1 := actualCWFixedPositiveShiftMarkerSmall21 k s hCW B
  let p : (Sma).Hom S X 0 := (literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff).hom
  let q : (Sma).Hom U Y 0 := (literalSignedShiftRowPositiveThetaSuspensionIso21 s T aAff).hom
  have h₁ : (Sma).comp (zero_add (1:ℤ)) x u = (Sma).comp (add_zero (1:ℤ)) v y :=
    actualCWFixedPositiveShiftMarker_naturalSmall31 k s hCW g
  have h₀ : (Sma).comp (zero_add (0:ℤ)) q z = (Sma).comp (zero_add (0:ℤ)) y p :=
    literalSignedShiftRowPositive_naturalTheta21 s aAff a
  have hL : literalCokerMarkerNatLeft21 s hCW aAff a =
      (Sma).comp (zero_add (1:ℤ)) x ((Sma).comp (add_zero (1:ℤ)) u p) := rfl
  have hR : literalCokerMarkerNatRight21 s hCW aAff a =
      (Sma).comp (add_zero (1:ℤ)) ((Sma).comp (add_zero (1:ℤ)) v q) z := rfl
  have hmain : (Sma).comp (zero_add (1:ℤ)) x ((Sma).comp (add_zero (1:ℤ)) u p) =
      (Sma).comp (add_zero (1:ℤ)) ((Sma).comp (add_zero (1:ℤ)) v q) z :=
    pasteLiteralCokerΓOneSquare21 (Sma) (S:=S) (T:=U) (X:=X) (Y:=Y) (A:=A) (B:=B)
      p q x y z u v h₁ h₀
  exact hL.trans (hmain.trans hR.symm)

#print axioms pasteLiteralCokerΓOneSquare21
#print axioms literalCokerPositiveSuspensionMarker21
#print axioms literalCokerPositiveSuspensionMarker_natural21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
