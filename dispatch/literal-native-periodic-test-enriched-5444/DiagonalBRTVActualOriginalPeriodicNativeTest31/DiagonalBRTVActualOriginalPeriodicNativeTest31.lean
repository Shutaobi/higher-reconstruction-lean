import HigherReconstruction.DiagonalBRTVOriginalPeriodicDG31
import HigherReconstruction.DiagonalBRTVOriginalNativeTestDist31

/-! Actual native original periodic model with its original
representable-Test Dist predicates (same labels and both maps).
No change of support model or comparison to geometric Dist is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

def actualNativeTestPeriodicCat31 : HigherReconstruction.Periodic.Cat.{u} S :=
  actualTableRawSumCat31 (actualTableHOnly31 T) (actualNativeTestHGradedDist31 T)

def actualNativeTestPeriodicDG31 :
    letI : HigherReconstruction.Periodic.Cat.Enriched k (actualNativeTestPeriodicCat31 T) :=
      actualTableRawSumCatEnriched31 (actualTableHOnly31 T) (actualNativeTestHGradedDist31 T)
    HigherReconstruction.Periodic.Cat.DG k (actualNativeTestPeriodicCat31 T) := by
  letI : HigherReconstruction.Periodic.Cat.Enriched k (actualNativeTestPeriodicCat31 T) :=
    actualTableRawSumCatEnriched31 (actualTableHOnly31 T) (actualNativeTestHGradedDist31 T)
  exact actualOriginalTablePeriodicDG31 T (actualNativeTestHGradedDist31 T) (actualNativeTestRawDist31 T)

def actualNativeTestPeriodicGrade31 (X Y : S) (i : ℤ) :
    T.Hom X Y i ≃+ (actualNativeTestPeriodicCat31 T).W X Y i :=
  (actualTablePeriodicHGradeEquiv31 T (actualNativeTestHGradedDist31 T) X Y i).toAddEquiv

theorem actualNativeTestPeriodicGrade_val31 {X Y : S} {i : ℤ} (x : T.Hom X Y i) :
    (actualNativeTestPeriodicGrade31 T X Y i x).val =
      actualTableRawSumIn31 (actualTableHOnly31 T) X Y i x := rfl

theorem actualNativeTestPeriodicGrade_post31 {A B C : S} {i j s : ℤ} (e : i+s=j)
    (x : T.Hom A B i) (y : T.Hom B C s) :
    (actualNativeTestPeriodicCat31 T).post (actualNativeTestPeriodicGrade31 T B C s y).property A i j e
        (actualNativeTestPeriodicGrade31 T A B i x) =
      actualNativeTestPeriodicGrade31 T A C j (T.comp ((add_comm s i).trans e) y x) := by
  exact Subtype.ext (actualTableRawSumMul_at_to31 (actualTableHOnly31 T) ((add_comm s i).trans e) y x)

theorem actualNativeTestPeriodicGrade_pre31 {A B C : S} {i j s : ℤ} (e : s+i=j)
    (x : T.Hom A B s) (y : T.Hom B C i) :
    (actualNativeTestPeriodicCat31 T).pre (actualNativeTestPeriodicGrade31 T A B s x).property C i j e
        (actualNativeTestPeriodicGrade31 T B C i y) =
      actualNativeTestPeriodicGrade31 T A C j (T.comp ((add_comm i s).trans e) y x) := by
  exact Subtype.ext (actualTableRawSumMul_at_to31 (actualTableHOnly31 T) ((add_comm i s).trans e) y x)

theorem actualNativeTestPeriodicDist_of_test31 {X Y Z : S} (t : T.Test X Y Z) (h : t.represents) :
    (actualNativeTestPeriodicCat31 T).Dist
        (actualNativeTestPeriodicGrade31 T X Y 0 (Table.degreeZero t.f)).val
        (actualNativeTestPeriodicGrade31 T Y Z 0 (Table.degreeZero t.i)).val
        (actualNativeTestPeriodicGrade31 T Z X (0+1) (actualNativeTestConnectingClass31 t h)).val :=
  actualNativeTestHGradedDist_of_test31 T t h

#print axioms actualNativeTestPeriodicDG31
#print axioms actualNativeTestPeriodicGrade31
#print axioms actualNativeTestPeriodicGrade_val31
#print axioms actualNativeTestPeriodicGrade_post31
#print axioms actualNativeTestPeriodicGrade_pre31
#print axioms actualNativeTestPeriodicDist_of_test31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
