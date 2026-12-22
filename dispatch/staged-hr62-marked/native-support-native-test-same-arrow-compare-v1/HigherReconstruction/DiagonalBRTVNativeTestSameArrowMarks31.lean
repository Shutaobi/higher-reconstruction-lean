import HigherReconstruction.DiagonalBRTVNativeTestSameArrowIso31

/-! The actual two marks of the same f-cone commute with the
specific H⁰ isomorphism produced by the original Test checks.
This fixes both the i arrow and the original connecting δ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (H cycles cls onCycles onH onH_cls onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z V W : S}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

variable {f : L.ZMap X Y 0} (c : NativeTestOnArrow31 f Z) (d : NativeTestOnArrow31 f V)

private theorem actualNativeTestYGen_checkClass31 (b : L.Test X Y Z) :
    onH (b.check Y) 0 (cls (mappingCone (Table.post Y b.f)) 0
      ⟨actualNativeTestConeYGen31 b,actualNativeTestConeYGen_d31 b⟩) = Table.degreeZero b.i := by
  rw [onH_cls]
  exact congrArg (cls (L.hom Y Z) 0) (Subtype.ext (actualNativeTestConeYGen_eval31 b))

theorem actualNativeTestOnArrow_i_mark31 (hc : c.test.represents) :
    L.comp (zero_add 0) (Table.degreeZero (actualNativeTestOnArrowMap31 c d hc))
      (Table.degreeZero c.i)=Table.degreeZero d.i := by
  let x := actualNativeTest_chooseIdConeLift31 c.test hc
  let a := actualNativeTestConePrecomposeCycle31 c.test x.x c.i
  let y : cycles (mappingCone (Table.post Y f)) 0 := ⟨actualNativeTestConeYGen31 c.test,actualNativeTestConeYGen_d31 c.test⟩
  have h₀ : onH (c.test.check Y) 0 (cls (mappingCone (Table.post Y f)) 0 a) =
      Table.degreeZero c.i := by
    have he := actualNativeTest_precompCheckH0_31 c.test x.x c.i
    rw [actualNativeTestIdLift_checkH31 c.test x,(L.unitH (Table.degreeZero c.i)).1] at he
    exact he
  have h : cls (mappingCone (Table.post Y f)) 0 a=cls (mappingCone (Table.post Y f)) 0 y :=
    (onH_bij (c.test.check Y) (hc Y) 0).injective
      (h₀.trans (actualNativeTestYGen_checkClass31 c.test).symm)
  have he := actualNativeTest_precompCheckH0_31 d.test x.x c.i
  rw [← actualNativeTestOnArrow_precompSame31 c d x.x c.i,← actualNativeTestOnArrowMap_cls31 c d hc] at he
  exact he.symm.trans ((congrArg (onH (d.test.check Y) 0) h).trans (actualNativeTestYGen_checkClass31 d.test))

theorem actualNativeTestOnArrow_delta_mark31 (hc : c.test.represents) (hd : d.test.represents) :
    L.comp (add_zero (0+1)) (actualNativeTestConnectingClass31 d.test hd)
      (Table.degreeZero (actualNativeTestOnArrowMap31 c d hc)) =
        actualNativeTestConnectingClass31 c.test hc := by
  let x := actualNativeTest_chooseIdConeLift31 c.test hc
  let y := actualNativeTest_chooseIdConeLift31 d.test hd
  let u := actualNativeTestOnArrowMap31 c d hc
  let a := actualNativeTestConePrecomposeCycle31 d.test y.x u
  have h₀ : onH (d.test.check Z) 0 (cls (mappingCone (Table.post Z f)) 0 a)=Table.degreeZero u := by
    have he := actualNativeTest_precompCheckH0_31 d.test y.x u
    rw [actualNativeTestIdLift_checkH31 d.test y,(L.unitH (Table.degreeZero u)).1] at he
    exact he
  have h : cls (mappingCone (Table.post Z f)) 0 a=cls (mappingCone (Table.post Z f)) 0 x.x :=
    (onH_bij (d.test.check Z) (hd Z) 0).injective
      (h₀.trans (actualNativeTestOnArrowMap_cls31 c d hc))
  change L.comp (add_zero (0+1))
      (cls (L.hom V X) (0+1) (actualNativeConeSecondCycle31 (Table.post V f) y.x)) (cls (L.hom Z V) 0 u) =
        cls (L.hom Z X) (0+1) (actualNativeConeSecondCycle31 (Table.post Z f) x.x)
  rw [Table.comp_cls]
  exact (congrArg (cls (L.hom Z X) (0+1)) (Subtype.ext rfl)).trans
    (actualNativeConeSecondCycle_clsCongr31 (Table.post Z f) 0 a x.x h)

#print axioms actualNativeTestOnArrow_i_mark31
#print axioms actualNativeTestOnArrow_delta_mark31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
