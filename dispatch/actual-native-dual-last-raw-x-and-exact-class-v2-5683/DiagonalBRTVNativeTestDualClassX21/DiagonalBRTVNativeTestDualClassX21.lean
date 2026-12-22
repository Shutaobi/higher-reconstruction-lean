import HigherReconstruction.DiagonalBRTVNativeTestDualRawX31
import HigherReconstruction.DiagonalBRTVNativeTestDualConsecutive21

/-! The exact contravariant X row from the same actual shifted
connecting class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls exacts)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

theorem nativeTestDual_X_exactSucc21 (ht : t.represents) (W : S) (n : ℤ)
    (x : L.Hom X W (n+1)) :
    L.comp (show n+1+(0+1)=n+1+1 by omega) x (actualNativeTestConnectingClass31 t ht) = 0 ↔
      ∃ v : L.Hom Y W (n+1), L.comp (add_zero (n+1)) v (Table.degreeZero t.f) = x := by
  constructor
  · obtain ⟨x,rfl⟩ := (exacts (L.hom X W) (n+1)).mkQ_surjective x
    intro hx
    let w := actualNativeTest_chooseIdConeLift31 t ht
    rw [nativeTestDualConnection_read21 t w ht,L.comp_cls] at hx
    obtain ⟨C,hC⟩ := (nativeTestDual_class_zero_iff21 (n+1)
      (L.zcomp (show n+1+(0+1)=n+1+1 by omega) x (nativeTestDualConnectionCycle21 t w))).mp hx
    obtain ⟨y⟩ := nativeTestDualXCoords_exists21 t w ht
    obtain ⟨v,P,hP⟩ := nativeTestDual_X_raw21 t w y n x C hC
    refine ⟨cls (L.hom Y W) (n+1) v,?_⟩
    rw [Table.degreeZero,L.comp_cls]
    exact (nativeTestDual_class_eq_iff21 n (L.zcomp (add_zero (n+1)) v t.f) x).mpr ⟨P,hP⟩
  · rintro ⟨v,rfl⟩
    rw [L.reassocH (add_zero (n+1)) (show n+1+(0+1)=n+1+1 by omega) (zero_add (0+1:ℤ))
      (show n+1+(0+1)=n+1+1 by omega),nativeTestDual_FS_zero21 t ht,nativeTestDual_comp_zeroRight21]

theorem nativeTestDual_X_exactAt21 (ht : t.represents) (W : S) {n m : ℤ}
    (e : n+1=m) (x : L.Hom X W n) :
    L.comp (show n+(0+1)=m by omega) x (actualNativeTestConnectingClass31 t ht) = 0 ↔
      ∃ v : L.Hom Y W n, L.comp (add_zero n) v (Table.degreeZero t.f) = x := by
  subst m
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, r+1=n := ⟨n-1,by omega⟩
  exact nativeTestDual_X_exactSucc21 t ht W r x

#print axioms nativeTestDual_X_exactAt21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
