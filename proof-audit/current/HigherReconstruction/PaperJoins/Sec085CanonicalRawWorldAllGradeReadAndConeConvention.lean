import HigherReconstruction.PaperJoins.Sec085ActualCanonicalRawTotalizedWorldAndStrictGradedReadEmbedding
import HigherReconstruction.DiagonalBRTVConvention
import HigherReconstruction.DiagonalBRTVMarkedConeClass31
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle21

/- The cone axiom for this specific old World is a theorem rather than
a selected geometric port. Only its first arrow is fixed; this is NOT the
full two-arrow assertion for an ordinary short exact sequence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalClasses
universe u v
variable {k : Type u} [Field k] {O : Type v} (T : Table.{u,u,v} k O)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
local notation "W₁" => actualNativeTableOldWorld85 T
local notation "I₁" => actualNativeTableOldWorldReadEmbedding85 T

/-- The original degree-graded comparison and the projection from
the actual raw World have the same action on every cohomology class.
The calculation is on cycles, not an abstract dimension count. -/
theorem actualNativeOldWorldGradedRead85 (X Y : O) (n : ℤ)
    (z : (actualNativeTableOldWorld85 T).enhancement.dg.Hom X Y n) :
    ((actualNativeTableOldWorld85 T).B.gradeClass X Y n z).val =
      (actualNativeTestPeriodicGrade31 T X Y n
        (onH ((actualNativeTableOldWorldReadEmbedding85 T).arrow.f X Y) n z)).val := by
  obtain ⟨x,rfl⟩ := (exacts ((W₁).enhancement.dg.hom X Y) n).mkQ_surjective z
  let y : T.ZMap X Y n := onCycles ((I₁).arrow.f X Y) n x
  have hy : actualTableRawChainsCycleEquiv31 T (actualNativeTestRawDist31 T) X Y n y =
      (W₁).B.chain.unpack X Y n x := by
    apply Subtype.ext
    change actualTableRawSumIn31 T X Y n ((actualTableRawSumGradeEquiv31 T X Y n).symm x.val) =
      x.val.val
    exact congrArg Subtype.val ((actualTableRawSumGradeEquiv31 T X Y n).apply_symm_apply x.val)
  change (actualTablePeriodicDGGradeCompare31 T (actualNativeTestHGradedDist31 T)
      (actualNativeTestRawDist31 T) X Y n
      ((actualTableRawChains31 T (actualNativeTestRawDist31 T)).cls X Y n ((W₁).B.chain.unpack X Y n x))).val =
    (actualTablePeriodicHGradeEquiv31 T (actualNativeTestHGradedDist31 T) X Y n
      (cls (T.hom X Y) n y)).val
  rw [← hy, ← actualTableRawChainsHCompare_cls31 T (actualNativeTestRawDist31 T) y,
    actualTablePeriodicDGGradeCompare_onNative31]

private theorem actualNativeTriangleFirstIff85 (X Y Z : O) (z : T.Hom X Y 0) :
    (∃ (b : (actualNativeTestPeriodicCat31 T).Hom Y Z)
       (d : (actualNativeTestPeriodicCat31 T).Hom Z X),
       (actualNativeTestPeriodicCat31 T).Triangle (actualNativeTestPeriodicGrade31 T X Y 0 z).val b d)
     ↔ T.ConeOverClass31 z Z := by
  constructor
  · rintro ⟨b,d,t⟩
    obtain ⟨c,hc,ha,_,_⟩ := t.dist
    refine ⟨c,?_,hc⟩
    apply (actualNativeTestPeriodicGrade31 T X Y 0).injective
    exact Subtype.ext ha.symm
  · rintro ⟨c,hf,hc⟩
    refine ⟨(actualNativeTestPeriodicGrade31 T Y Z 0 (Table.degreeZero c.i)).val,
      (actualNativeTestPeriodicGrade31 T Z X (0+1) (actualNativeTestConnectingClass31 c hc)).val,?_⟩
    rw [← hf]
    exact nativeTestPeriodicTriangle21 c hc

theorem actualNativeOldWorldConeConvention85 : (actualNativeTableOldWorld85 T).B.ConeConvention := by
  intro X Y Z f
  rw [actualNativeOldWorldGradedRead85]
  let F : (W₁).enhancement.dg.Arrow T := (I₁).arrow
  exact (actualNativeTriangleFirstIff85 T X Y Z (onH (F.f X Y) 0 (Table.degreeZero f))).trans
    ((F.coneOverClass31 (Table.degreeZero f) Z).symm.trans (Table.coneOverClass31_hasCone f Z))

#print axioms actualNativeOldWorldGradedRead85
#print axioms actualNativeOldWorldConeConvention85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end