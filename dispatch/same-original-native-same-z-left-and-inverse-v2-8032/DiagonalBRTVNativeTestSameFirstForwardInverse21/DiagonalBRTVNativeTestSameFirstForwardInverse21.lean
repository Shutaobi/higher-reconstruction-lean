import HigherReconstruction.DiagonalBRTVNativeTestSameFirstForwardRightSquare21
import HigherReconstruction.DiagonalBRTVNativeConeTestRightNaturality31

/-! The reverse of the specified same-first native map is the same
identity-lift construction with the tests exchanged. Compute both
inverse laws for those two maps, not for an existential Match. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (H cycles cls onH onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y Z V : S}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem sameFirstInverseLiftCheck21 (c : L.Test X Y Z) (hc : c.represents) :
    onH (c.check Z) 0 (cls (mappingCone (Table.post Z c.f)) 0
      (actualNativeTest_chooseIdConeLift31 c hc).x) = L.ident Z := by
  let x := actualNativeTest_chooseIdConeLift31 c hc
  exact actualNativeQuasiLift_classReadAt31 (c.check Z) (show (-1:ℤ)+1=0 by decide)
    x.x (⟨L.id Z,L.closed Z⟩ : cycles (L.hom Z Z) 0) x.b x.eq

theorem actualNativeTestSameFirstForward_rightInv21
    (c : L.Test X Y Z) (d : L.Test X Y V) (e : c.f = d.f)
    (hc : c.represents) (hd : d.represents) :
    L.comp (zero_add (0:ℤ))
        (Table.degreeZero (actualNativeTestSameFirstForward21 c d e hc))
        (Table.degreeZero (actualNativeTestSameFirstForward21 d c e.symm hd)) =
      L.ident V := by
  obtain ⟨f,i,h,dh⟩ := c
  obtain ⟨g,j,b,db⟩ := d
  change f = g at e
  subst g
  let t : L.Test X Y Z := ⟨f,i,h,dh⟩
  let u : L.Test X Y V := ⟨f,j,b,db⟩
  have ht : t.represents := hc
  have hu : u.represents := hd
  let z := actualNativeTestSameFirstForward21 t u rfl ht
  let z' := actualNativeTestSameFirstForward21 u t rfl hu
  let x : H (mappingCone (Table.post Z f)) 0 :=
    cls (mappingCone (Table.post Z t.f)) 0 (actualNativeTest_chooseIdConeLift31 t ht).x
  let y : H (mappingCone (Table.post V f)) 0 :=
    cls (mappingCone (Table.post V u.f)) 0 (actualNativeTest_chooseIdConeLift31 u hu).x
  let w : H (mappingCone (Table.post V f)) 0 :=
    onH (Table.conePostRightClosedChain31 f z') 0 x
  have hx : onH (t.check Z) 0 x = L.ident Z := sameFirstInverseLiftCheck21 t ht
  have hy : onH (u.check V) 0 y = L.ident V := sameFirstInverseLiftCheck21 u hu
  have hz : Table.degreeZero z = onH (u.check Z) 0 x :=
    actualNativeTestSameFirstForward_cls21 t u rfl ht
  have hz' : Table.degreeZero z' = onH (t.check V) 0 y :=
    actualNativeTestSameFirstForward_cls21 u t rfl hu
  have ht_w : onH (t.check V) 0 w = Table.degreeZero z' :=
    (t.onH_rightClosed31 z' x).trans
      ((congrArg (fun a : L.Hom Z Z 0 =>
        L.comp (zero_add (0:ℤ)) a (Table.degreeZero z')) hx).trans
          (L.unitH (Table.degreeZero z')).1)
  have hw : w = y := (onH_bij (t.check V) (ht V) 0).injective (ht_w.trans hz')
  calc
    _ = onH (u.check V) 0 w :=
      ((u.onH_rightClosed31 z' x).trans
        (congrArg (fun a : L.Hom Z V 0 =>
          L.comp (zero_add (0:ℤ)) a (Table.degreeZero z')) hz.symm)).symm
    _ = onH (u.check V) 0 y := congrArg (onH (u.check V) 0) hw
    _ = _ := hy

theorem actualNativeTestSameFirstForward_leftInv21
    (c : L.Test X Y Z) (d : L.Test X Y V) (e : c.f = d.f)
    (hc : c.represents) (hd : d.represents) :
    L.comp (zero_add (0:ℤ))
        (Table.degreeZero (actualNativeTestSameFirstForward21 d c e.symm hd))
        (Table.degreeZero (actualNativeTestSameFirstForward21 c d e hc)) =
      L.ident Z :=
  actualNativeTestSameFirstForward_rightInv21 d c e.symm hd hc

#print axioms actualNativeTestSameFirstForward_rightInv21
#print axioms actualNativeTestSameFirstForward_leftInv21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
