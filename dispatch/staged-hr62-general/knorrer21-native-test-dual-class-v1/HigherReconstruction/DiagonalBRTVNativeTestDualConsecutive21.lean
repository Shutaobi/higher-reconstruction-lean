import HigherReconstruction.DiagonalBRTVNativeTestCovariantFirstExact31
import HigherReconstruction.DiagonalBRTVNativeTestCovariantRemainingExact31

/-! Successive compositions vanish in the exact same H* triangle,
from the already checked three covariant exactness laws at identity
classes. No choice of a second connecting morphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls exacts)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z A B C : S} (t : L.Test X Y Z)

theorem nativeTestDual_comp_zeroRight21 {p q n : ℤ} (e : p+q=n) (x : L.Hom B C p) :
    L.comp e x (0 : L.Hom A B q) = 0 := by
  obtain ⟨x,rfl⟩ := (exacts (L.hom B C) p).mkQ_surjective x
  let z : L.ZMap A B q := 0
  have hz : cls (L.hom A B) q z = 0 := map_zero _
  calc
    _ = L.comp e (cls (L.hom B C) p x) (cls (L.hom A B) q z) := by rw [hz]
    _ = cls (L.hom A C) n (L.zcomp e x z) := L.comp_cls e x z
    _ = 0 := (congrArg (cls (L.hom A C) n)
      (show L.zcomp e x z = 0 from Subtype.ext (map_zero (L.m e x.val)))).trans (map_zero _)

theorem nativeTestDual_IF_zero21 (ht : t.represents) :
    L.comp (zero_add (0:ℤ)) (Table.degreeZero t.i) (Table.degreeZero t.f) = 0 :=
  (Table.postH t.i (Table.degreeZero t.f)).symm.trans
    ((actualNativeTest_covariantFirstExact31 t ht X 0 (Table.degreeZero t.f)).mpr
      ⟨L.ident X,(Table.postH t.f (L.ident X)).trans (L.unitH (Table.degreeZero t.f)).2⟩)

theorem nativeTestDual_SI_zero21 (ht : t.represents) :
    L.comp (add_zero (0+1:ℤ)) (actualNativeTestConnectingClass31 t ht) (Table.degreeZero t.i) = 0 :=
  (actualNativeTest_covariantMiddleExact31 t ht Y 0 (Table.degreeZero t.i)).mpr
    ⟨L.ident Y,(Table.postH t.i (L.ident Y)).trans (L.unitH (Table.degreeZero t.i)).2⟩

theorem nativeTestDual_FS_zero21 (ht : t.represents) :
    L.comp (zero_add (0+1:ℤ)) (Table.degreeZero t.f) (actualNativeTestConnectingClass31 t ht) = 0 :=
  (Table.postH t.f (actualNativeTestConnectingClass31 t ht)).symm.trans
    ((actualNativeTest_covariantTailExact31 t ht Z 0 (actualNativeTestConnectingClass31 t ht)).mpr
      ⟨L.ident Z,(L.unitH (actualNativeTestConnectingClass31 t ht)).2⟩)

#print axioms nativeTestDual_comp_zeroRight21
#print axioms nativeTestDual_IF_zero21
#print axioms nativeTestDual_SI_zero21
#print axioms nativeTestDual_FS_zero21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
