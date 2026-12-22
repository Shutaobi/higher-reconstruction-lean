import HigherReconstruction.DiagonalBRTVCWFixedPositiveShiftMarkerNaturality31
import HigherReconstruction.DiagonalBRTVCWNativeWordChainLiftTheta31
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsActualThetaConnectingPositiveSmall21

/-! Descend the verified naturality of the fixed positive CW marker to
the same small SY Hom groups. Both ordinary maps are the original Θ
maps, not arbitrary zero words or new shift comparisons. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.OmegaCup31
open DiagonalClasses (onH)
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGrade_comp31)
universe u v w

private theorem cwFixedMarkerNatural_down31
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
    {X Y A B : O}
    (x : L.Hom A B 0) (y : L.Hom X Y 0)
    (xUp : (liftTable L).Hom A B 0) (yUp : (liftTable L).Hom X Y 0)
    (uUp : (liftTable L).Hom X A 1) (vUp : (liftTable L).Hom Y B 1)
    (hx : xUp = liftHGradeEquiv31 (L.hom A B) 0 x)
    (hy : yUp = liftHGradeEquiv31 (L.hom X Y) 0 y)
    (h : (liftTable L).comp (zero_add (1:ℤ)) xUp uUp =
      (liftTable L).comp (add_zero (1:ℤ)) vUp yUp) :
    L.comp (zero_add (1:ℤ)) x ((liftHGradeEquiv31 (L.hom X A) 1).symm uUp) =
      L.comp (add_zero (1:ℤ)) ((liftHGradeEquiv31 (L.hom Y B) 1).symm vUp) y := by
  let U := liftHGradeEquiv31 (L.hom X A) 1
  let V := liftHGradeEquiv31 (L.hom Y B) 1
  let E := liftHGradeEquiv31 (L.hom X B) 1
  let u := U.symm uUp
  let v := V.symm vUp
  have hleft : E (L.comp (zero_add (1:ℤ)) x u) =
      (liftTable L).comp (zero_add (1:ℤ)) xUp uUp := by
    calc
      _ = (liftTable L).comp (zero_add (1:ℤ))
          (liftHGradeEquiv31 (L.hom A B) 0 x) (U u) :=
        liftHGrade_comp31 L (zero_add (1:ℤ)) x u
      _ = (liftTable L).comp (zero_add (1:ℤ)) xUp (U u) :=
        congrArg (fun z : (liftTable L).Hom A B 0 =>
          (liftTable L).comp (zero_add (1:ℤ)) z (U u)) hx.symm
      _ = _ := congrArg (fun z : (liftTable L).Hom X A 1 =>
          (liftTable L).comp (zero_add (1:ℤ)) xUp z) (U.apply_symm_apply uUp)
  have hright : E (L.comp (add_zero (1:ℤ)) v y) =
      (liftTable L).comp (add_zero (1:ℤ)) vUp yUp := by
    calc
      _ = (liftTable L).comp (add_zero (1:ℤ)) (V v)
          (liftHGradeEquiv31 (L.hom X Y) 0 y) :=
        liftHGrade_comp31 L (add_zero (1:ℤ)) v y
      _ = (liftTable L).comp (add_zero (1:ℤ)) (V v) yUp :=
        congrArg (fun z : (liftTable L).Hom X Y 0 =>
          (liftTable L).comp (add_zero (1:ℤ)) (V v) z) hy.symm
      _ = _ := congrArg (fun z : (liftTable L).Hom Y B 1 =>
          (liftTable L).comp (add_zero (1:ℤ)) z yUp) (V.apply_symm_apply vUp)
  exact E.injective (hleft.trans (h.trans hright.symm))

variable (k : Type u) [Field k] {R I : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] [Fintype I] {F : P k I}
  (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
local notation "Sma" => actualSYTable31 k (R:=R)
local notation "Upa" => liftTable (actualSYTable31 k (R:=R))
local notation "Tha" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "Kpa" => nativePerfectK31 R

/-- The very same signed shifted map of the selected bounded objects. -/
private def cwChosenFibreShiftOneArrow31 {A B : BoundedCoh R} (f : A ⟶ B) :
    nativeShift31 A 1 ⟶ nativeShift31 B 1 :=
  nativeShiftChain31 (A:=A) (B:=B) f 1

private def cwChosenFibreThetaZero31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (Sma).Hom A B 0 :=
  (Tha).map f

private def cwChosenFibreWordThetaUp31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (Upa).Hom A B 0 :=
  let CWa := nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
  onH (CWa.f A B) 0 (Table.degreeZero (nativeWordChainCycle31 k Kpa f))

private theorem cwChosenFibreWordThetaUp_eq31 {A B : BoundedCoh R} (f : A ⟶ B) :
    cwChosenFibreWordThetaUp31 k s hCW f =
      liftHGradeEquiv31 ((Sma).hom A B) 0 (cwChosenFibreThetaZero31 k f) :=
  actualCWNativeWordChain_liftTheta31 k s hCW f

private def cwChosenFibreShiftNaturalLeft31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (Sma).Hom (nativeShift31 A 1) B 1 :=
  (Sma).comp (zero_add (1:ℤ)) (cwChosenFibreThetaZero31 k f)
    (actualCWFixedPositiveShiftMarkerSmall21 k s hCW A)

private def cwChosenFibreShiftNaturalRight31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (Sma).Hom (nativeShift31 A 1) B 1 :=
  (Sma).comp (add_zero (1:ℤ)) (actualCWFixedPositiveShiftMarkerSmall21 k s hCW B)
    (cwChosenFibreThetaZero31 k (cwChosenFibreShiftOneArrow31 f))

private theorem cwChosenFibreShiftUp_square31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (Upa).comp (zero_add (1:ℤ)) (cwChosenFibreWordThetaUp31 k s hCW f)
        (actualCWFixedPositiveShiftMarkerLift21 k s hCW A) =
      (Upa).comp (add_zero (1:ℤ)) (actualCWFixedPositiveShiftMarkerLift21 k s hCW B)
        (cwChosenFibreWordThetaUp31 k s hCW (cwChosenFibreShiftOneArrow31 f)) :=
  actualCWFixedPositiveShiftMarker_naturalLift31 k s hCW f

theorem actualCWFixedPositiveShiftMarker_naturalSmall31 {A B : BoundedCoh R} (f : A ⟶ B) :
    cwChosenFibreShiftNaturalLeft31 k s hCW f = cwChosenFibreShiftNaturalRight31 k s hCW f := by
  let X : BoundedCoh R := nativeShift31 A 1
  let Y : BoundedCoh R := nativeShift31 B 1
  let f₁ : X ⟶ Y := cwChosenFibreShiftOneArrow31 f
  let x : (Sma).Hom A B 0 := cwChosenFibreThetaZero31 k f
  let y : (Sma).Hom X Y 0 := cwChosenFibreThetaZero31 k f₁
  let z : (Upa).Hom A B 0 := cwChosenFibreWordThetaUp31 k s hCW f
  let w₁ : (Upa).Hom X Y 0 := cwChosenFibreWordThetaUp31 k s hCW f₁
  let uUp : (Upa).Hom X A 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW A
  let vUp : (Upa).Hom Y B 1 := actualCWFixedPositiveShiftMarkerLift21 k s hCW B
  have hz : z = liftHGradeEquiv31 ((Sma).hom A B) 0 x :=
    cwChosenFibreWordThetaUp_eq31 k s hCW f
  have hw : w₁ = liftHGradeEquiv31 ((Sma).hom X Y) 0 y :=
    cwChosenFibreWordThetaUp_eq31 k s hCW f₁
  have h : (Upa).comp (zero_add (1:ℤ)) z uUp =
      (Upa).comp (add_zero (1:ℤ)) vUp w₁ :=
    cwChosenFibreShiftUp_square31 k s hCW f
  let u : (Sma).Hom X A 1 := (liftHGradeEquiv31 ((Sma).hom X A) 1).symm uUp
  let v : (Sma).Hom Y B 1 := (liftHGradeEquiv31 ((Sma).hom Y B) 1).symm vUp
  have hL : cwChosenFibreShiftNaturalLeft31 k s hCW f =
      (Sma).comp (zero_add (1:ℤ)) x u := rfl
  have hR : cwChosenFibreShiftNaturalRight31 k s hCW f =
      (Sma).comp (add_zero (1:ℤ)) v y := rfl
  exact hL.trans ((cwFixedMarkerNatural_down31 (Sma) x y z w₁ uUp vUp hz hw h).trans hR.symm)

#print axioms cwFixedMarkerNatural_down31
#print axioms actualCWFixedPositiveShiftMarker_naturalSmall31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
