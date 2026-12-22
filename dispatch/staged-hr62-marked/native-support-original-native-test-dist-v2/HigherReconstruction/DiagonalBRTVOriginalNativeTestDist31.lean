import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31
import HigherReconstruction.DiagonalBRTVOriginalPeriodicDG31

/-! Exact Dist predicates built on the original raw and H* sums from
the actual representable Test and its actual connecting class. The
H* relation is independent of an arbitrary choice of lift. This
does not assert the six exactness laws of Cat.Triangle or identify
the relation with a geometric localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalClasses
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

def actualNativeTestRawDist31 : actualTableRawSumDistType31 T :=
  fun {X Y Z} a b c =>
    ∃ t : T.Test X Y Z, t.represents ∧
      ∃ w : NativeTestIdConeLift31 t,
        a = actualTableRawSumIn31 T X Y 0 t.f.val ∧
        b = actualTableRawSumIn31 T Y Z 0 t.i.val ∧
        c = actualTableRawSumIn31 T Z X (0+1)
          (actualNativeConeSecondCycle31 (Table.post Z t.f) w.x).val

def actualNativeTestHGradedDist31 : actualTableRawSumDistType31 (actualTableHOnly31 T) :=
  fun {X Y Z} a b c =>
    ∃ (t : T.Test X Y Z) (ht : t.represents),
      a = actualTableRawSumIn31 (actualTableHOnly31 T) X Y 0 (Table.degreeZero t.f) ∧
      b = actualTableRawSumIn31 (actualTableHOnly31 T) Y Z 0 (Table.degreeZero t.i) ∧
      c = actualTableRawSumIn31 (actualTableHOnly31 T) Z X (0+1) (actualNativeTestConnectingClass31 t ht)

theorem actualNativeTestHGradedDist_of_test31 {X Y Z : S} (t : T.Test X Y Z) (ht : t.represents) :
    actualNativeTestHGradedDist31 T
      (actualTableRawSumIn31 (actualTableHOnly31 T) X Y 0 (Table.degreeZero t.f))
      (actualTableRawSumIn31 (actualTableHOnly31 T) Y Z 0 (Table.degreeZero t.i))
      (actualTableRawSumIn31 (actualTableHOnly31 T) Z X (0+1) (actualNativeTestConnectingClass31 t ht)) :=
  ⟨t,ht,rfl,rfl,rfl⟩

theorem actualNativeTestHGradedDist_exists_iff_IsCone31 (X Y Z : S) :
    (∃ a : actualTableRawSum31 (actualTableHOnly31 T) X Y,
      ∃ b : actualTableRawSum31 (actualTableHOnly31 T) Y Z,
      ∃ c : actualTableRawSum31 (actualTableHOnly31 T) Z X, actualNativeTestHGradedDist31 T a b c)
    ↔ T.IsCone X Y Z := by
  constructor
  · rintro ⟨a,b,c,t,ht,_⟩
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨_,_,_,actualNativeTestHGradedDist_of_test31 T t ht⟩

def actualOriginalTablePeriodicDGOfTests31 :
    letI := actualTableRawSumCatEnriched31 (actualTableHOnly31 T) (actualNativeTestHGradedDist31 T)
    HigherReconstruction.Periodic.Cat.DG k
      (actualTableRawSumCat31 (actualTableHOnly31 T) (actualNativeTestHGradedDist31 T)) :=
  actualOriginalTablePeriodicDG31 T (actualNativeTestHGradedDist31 T) (actualNativeTestRawDist31 T)

#print axioms actualNativeTestHGradedDist_of_test31
#print axioms actualNativeTestHGradedDist_exists_iff_IsCone31
#print axioms actualOriginalTablePeriodicDGOfTests31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
