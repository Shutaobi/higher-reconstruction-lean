import HigherReconstruction.DiagonalBRTVNativeTestSameFirstForwardLeftSquare21
import HigherReconstruction.DiagonalBRTVNativeTestSameFirstForwardInverse21

/-! One named isomorphism for the two original native Tests on the
same literal first arrow. The existing Match fields use the already
specified forward and reverse identity-lift maps and their inverse
laws. The two remaining squares are read from the existing equations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y Z V : S}

def actualNativeTestSameFirstForwardMatch21
    (c : L.Test X Y Z) (d : L.Test X Y V) (e : c.f = d.f)
    (hc : c.represents) (hd : d.represents) : L.Match Z V where
  f := actualNativeTestSameFirstForward21 c d e hc
  g := actualNativeTestSameFirstForward21 d c e.symm hd
  gf := actualNativeTestSameFirstForward_leftInv21 c d e hc hd
  fg := actualNativeTestSameFirstForward_rightInv21 c d e hc hd

theorem actualNativeTestSameFirstTriangleIso21
    (c : L.Test X Y Z) (d : L.Test X Y V) (e : c.f = d.f)
    (hc : c.represents) (hd : d.represents) :
    let m := actualNativeTestSameFirstForwardMatch21 c d e hc hd
    m.f = actualNativeTestSameFirstForward21 c d e hc ∧
      m.g = actualNativeTestSameFirstForward21 d c e.symm hd ∧
      Table.degreeZero c.f = Table.degreeZero d.f ∧
      L.comp (zero_add (0:ℤ)) (Table.degreeZero m.f) (Table.degreeZero c.i) =
        Table.degreeZero d.i ∧
      L.comp (add_zero ((0:ℤ)+1)) (actualNativeTestConnectingClass31 d hd)
        (Table.degreeZero m.f) = actualNativeTestConnectingClass31 c hc :=
  ⟨rfl, rfl, congrArg (fun a : L.ZMap X Y 0 => Table.degreeZero a) e,
    actualNativeTestSameFirstForward_inclusion21 c d e hc,
    actualNativeTestSameFirstForward_connecting21 c d e hc hd⟩

#print axioms actualNativeTestSameFirstForwardMatch21
#print axioms actualNativeTestSameFirstTriangleIso21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
