import HigherReconstruction.PaperJoins.Sec085CanonicalRawWorldAllGradeReadAndConeConvention
import HigherReconstruction.DiagonalBRTVStrictConeFunctorPreservesShifts31

/-! In the canonical old-world display, read is not merely a quasi
embedding; its component maps are the actual inverse raw direct-sum
projection. Construct the opposite strict map by the homogeneous
inclusion and check both inverse laws on every literal cochain and
on every Hⁿ class. This is NOT an inverse to an arbitrary old
embedding chosen in GenuineOldPeriodicDGRead85. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.PointRecovery.Morita
open DiagonalTower DiagonalClasses
universe u v
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 1600000
variable {k : Type u} [Field k] {O : Type v} (T : Table.{u,u,v} k O)
local notation "W" => actualNativeTableOldWorld85 T
local notation "E" => actualNativeTableOldWorldReadEmbedding85 T

/-- The strict native-to-totalized map on precisely the same object
labels; the full map in degree n is the actual graded inclusion. -/
def actualNativeTableOldWorldWrite85 :
    Table.StrictConeFunctor31 T (W).enhancement.dg id where
  map X Y := {
    app n := (actualTableRawSumGradeEquiv31 T X Y n).toLinearMap
    comm n x := Subtype.ext (actualTableRawSumD_at31 T X Y n x) }
  unit _ := rfl
  comp e x y := (Subtype.ext (actualTableRawSumMul_at_to31 T e x y)).symm

theorem actualCanonicalOldReadWriteOnCochains85 (X Y : O) (n : ℤ)
    (x : (T.hom X Y).X n) :
    ((E).arrow.f X Y).app n (((actualNativeTableOldWorldWrite85 T).map X Y).app n x) = x :=
  (actualTableRawSumGradeEquiv31 T X Y n).symm_apply_apply x

theorem actualCanonicalOldWriteReadOnCochains85 (X Y : O) (n : ℤ)
    (x : ((W).enhancement.dg.hom X Y).X n) :
    ((actualNativeTableOldWorldWrite85 T).map X Y).app n (((E).arrow.f X Y).app n x) = x :=
  (actualTableRawSumGradeEquiv31 T X Y n).apply_symm_apply x

theorem actualCanonicalOldReadWriteOnH85 (X Y : O) (n : ℤ)
    (a : T.Hom X Y n) :
    onH ((E).arrow.f X Y) n (onH ((actualNativeTableOldWorldWrite85 T).map X Y) n a) = a := by
  obtain ⟨x,rfl⟩ := (exacts (T.hom X Y) n).mkQ_surjective a
  let f := (actualNativeTableOldWorldWrite85 T).map X Y
  let g := (E).arrow.f X Y
  let y : cycles ((W).enhancement.dg.hom X Y) n := onCycles f n x
  calc
    _ = onH g n (cls ((W).enhancement.dg.hom X Y) n y) :=
      congrArg (onH g n) (onH_cls f x)
    _ = cls (T.hom X Y) n (onCycles g n y) := onH_cls g y
    _ = _ := congrArg (cls (T.hom X Y) n)
      (Subtype.ext (actualCanonicalOldReadWriteOnCochains85 T X Y n x.val))

theorem actualCanonicalOldWriteReadOnH85 (X Y : O) (n : ℤ)
    (a : (W).enhancement.dg.Hom X Y n) :
    onH ((actualNativeTableOldWorldWrite85 T).map X Y) n (onH ((E).arrow.f X Y) n a) = a := by
  obtain ⟨x,rfl⟩ := (exacts ((W).enhancement.dg.hom X Y) n).mkQ_surjective a
  let f := (E).arrow.f X Y
  let g := (actualNativeTableOldWorldWrite85 T).map X Y
  let y : cycles (T.hom X Y) n := onCycles f n x
  calc
    _ = onH g n (cls (T.hom X Y) n y) :=
      congrArg (onH g n) (onH_cls f x)
    _ = cls ((W).enhancement.dg.hom X Y) n (onCycles g n y) := onH_cls g y
    _ = _ := congrArg (cls ((W).enhancement.dg.hom X Y) n)
      (Subtype.ext (actualCanonicalOldWriteReadOnCochains85 T X Y n x.val))

theorem actualCanonicalOldWriteCohomGradeRead85 (X Y : O) (n : ℤ)
    (a : T.Hom X Y n) :
    ((W).B.gradeClass X Y n (onH ((actualNativeTableOldWorldWrite85 T).map X Y) n a)).val =
      (actualNativeTestPeriodicGrade31 T X Y n a).val := by
  rw [actualNativeOldWorldGradedRead85,actualCanonicalOldReadWriteOnH85]

#print axioms actualNativeTableOldWorldWrite85
#print axioms actualCanonicalOldReadWriteOnCochains85
#print axioms actualCanonicalOldWriteReadOnCochains85
#print axioms actualCanonicalOldReadWriteOnH85
#print axioms actualCanonicalOldWriteReadOnH85
#print axioms actualCanonicalOldWriteCohomGradeRead85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
