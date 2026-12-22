import HigherReconstruction.DiagonalBRTVNativeTestSameFirstForwardRightSquare21
import HigherReconstruction.DiagonalBRTVNativeTestConeIncludeNaturality31
import HigherReconstruction.DiagonalBRTVNativeConeTestRightNaturality31

/-! The left square of the very same fixed-first native forward
map used in the right square. There is no new choice of a map of
third vertices, no Match premise and no invertibility claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (H cycles cls onCycles onH onH_cls onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y Z V : S}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem nativeTestCheckIdentityInclusion21 (t : L.Test X Y V) :
    onH (t.check Y) 0
        (onH (actualNativeConeInclude31 (Table.post Y t.f)) 0 (L.ident Y)) =
      Table.degreeZero t.i := by
  let oneY : L.ZMap Y Y 0 := ⟨L.id Y,L.closed Y⟩
  have hz : onCycles (Table.post Y t.i) 0 oneY =
      L.zcomp (zero_add (0:ℤ)) t.i oneY := Subtype.ext rfl
  have hp : onH (Table.post Y t.i) 0 (L.ident Y) =
      L.comp (zero_add (0:ℤ)) (Table.degreeZero t.i) (L.ident Y) :=
    (onH_cls (Table.post Y t.i) oneY).trans
      ((congrArg (cls (L.hom Y V) 0) hz).trans
        (L.comp_cls (zero_add (0:ℤ)) t.i oneY).symm)
  exact (actualNativeTestConeInclude_checkH31 t Y 0 (L.ident Y)).trans
    (hp.trans (L.unitH (Table.degreeZero t.i)).2)

theorem actualNativeTestSameFirstForward_inclusion21
    (c : L.Test X Y Z) (d : L.Test X Y V) (e : c.f = d.f)
    (hc : c.represents) :
    L.comp (zero_add (0:ℤ)) (Table.degreeZero (actualNativeTestSameFirstForward21 c d e hc))
        (Table.degreeZero c.i) =
      Table.degreeZero d.i := by
  obtain ⟨f,i,h,dh⟩ := c
  obtain ⟨g,j,b,db⟩ := d
  change f = g at e
  subst g
  let t : L.Test X Y Z := ⟨f,i,h,dh⟩
  let u : L.Test X Y V := ⟨f,j,b,db⟩
  have ht : t.represents := hc
  let x₀ := actualNativeTest_chooseIdConeLift31 t ht
  let x : H (mappingCone (Table.post Z f)) 0 :=
    cls (mappingCone (Table.post Z t.f)) 0 x₀.x
  have hx : onH (t.check Z) 0 x = L.ident Z :=
    actualNativeQuasiLift_classReadAt31 (t.check Z) (show (-1:ℤ)+1=0 by decide)
      x₀.x (⟨L.id Z,L.closed Z⟩ : cycles (L.hom Z Z) 0) x₀.b x₀.eq
  let y : H (mappingCone (Table.post Y f)) 0 :=
    onH (Table.conePostRightClosedChain31 f i) 0 x
  let y₀ : H (mappingCone (Table.post Y f)) 0 :=
    onH (actualNativeConeInclude31 (Table.post Y f)) 0 (L.ident Y)
  have ht_y : onH (t.check Y) 0 y = Table.degreeZero i :=
    (t.onH_rightClosed31 i x).trans
      ((congrArg (fun q : L.Hom Z Z 0 =>
        L.comp (zero_add (0:ℤ)) q (Table.degreeZero i)) hx).trans
          (L.unitH (Table.degreeZero i)).1)
  have hyy : y = y₀ :=
    (onH_bij (t.check Y) (ht Y) 0).injective
      (ht_y.trans (nativeTestCheckIdentityInclusion21 t).symm)
  have hz : Table.degreeZero (actualNativeTestSameFirstForward21 t u rfl ht) =
      onH (u.check Z) 0 x :=
    actualNativeTestSameFirstForward_cls21 t u rfl ht
  calc
    _ = onH (u.check Y) 0 y :=
      ((u.onH_rightClosed31 i x).trans
        (congrArg (fun q : L.Hom Z V 0 =>
          L.comp (zero_add (0:ℤ)) q (Table.degreeZero i)) hz.symm)).symm
    _ = onH (u.check Y) 0 y₀ := congrArg (onH (u.check Y) 0) hyy
    _ = _ := nativeTestCheckIdentityInclusion21 u

#print axioms actualNativeTestSameFirstForward_inclusion21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
