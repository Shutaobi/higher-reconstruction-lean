import HigherReconstruction.DiagonalBRTVNativeTestSameArrowData31

/-! Invertibility of the exact actual map between the two
representing objects, taking both identity lifts through the same
cone and using genuine quasi injectivity in that same complex. -/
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

theorem actualNativeTestOnArrowMap_rightInv31 (hc : c.test.represents) (hd : d.test.represents) :
    L.comp (zero_add 0) (Table.degreeZero (actualNativeTestOnArrowMap31 c d hc))
      (Table.degreeZero (actualNativeTestOnArrowMap31 d c hd))=L.ident V := by
  let x := actualNativeTest_chooseIdConeLift31 c.test hc
  let y := actualNativeTest_chooseIdConeLift31 d.test hd
  let b := actualNativeTestOnArrowMap31 d c hd
  let a := actualNativeTestConePrecomposeCycle31 c.test x.x b
  have h₀ : onH (c.test.check V) 0 (cls (mappingCone (Table.post V f)) 0 a) =
      Table.degreeZero b := by
    have he := actualNativeTest_precompCheckH0_31 c.test x.x b
    rw [actualNativeTestIdLift_checkH31 c.test x,(L.unitH (Table.degreeZero b)).1] at he
    exact he
  have h : cls (mappingCone (Table.post V f)) 0 a = cls (mappingCone (Table.post V f)) 0 y.x :=
    (onH_bij (c.test.check V) (hc V) 0).injective
      (h₀.trans (actualNativeTestOnArrowMap_cls31 d c hd))
  have he : onH (d.test.check V) 0 (cls (mappingCone (Table.post V f)) 0 a) =
      L.comp (zero_add 0) (Table.degreeZero (actualNativeTestOnArrowMap31 c d hc)) (Table.degreeZero b) := by
    have h' := actualNativeTest_precompCheckH0_31 d.test x.x b
    rw [← actualNativeTestOnArrow_precompSame31 c d x.x b] at h'
    rw [← actualNativeTestOnArrowMap_cls31 c d hc] at h'
    exact h'
  exact he.symm.trans ((congrArg (onH (d.test.check V) 0) h).trans
    (actualNativeTestIdLift_checkH31 d.test y))

def actualNativeTestOnArrowMatch31 (hc : c.test.represents) (hd : d.test.represents) : L.Match Z V :=
  ⟨actualNativeTestOnArrowMap31 c d hc,actualNativeTestOnArrowMap31 d c hd,
    actualNativeTestOnArrowMap_rightInv31 d c hd hc,actualNativeTestOnArrowMap_rightInv31 c d hc hd⟩

#print axioms actualNativeTestOnArrowMap_rightInv31
#print axioms actualNativeTestOnArrowMatch31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
