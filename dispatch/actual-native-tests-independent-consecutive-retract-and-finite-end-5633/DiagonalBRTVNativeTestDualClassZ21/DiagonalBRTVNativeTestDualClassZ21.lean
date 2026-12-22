import HigherReconstruction.DiagonalBRTVNativeTestDualRawZ31
import HigherReconstruction.DiagonalBRTVNativeTestDualConsecutive21

/-! The exact contravariant Z row, using the chosen actual
connecting class and the genuine zero-class boundary criterion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls exacts)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

theorem nativeTestDual_Z_exactSucc21 (ht : t.represents) (W : S) (n : ℤ)
    (z : L.Hom Z W (n+1)) :
    L.comp (add_zero (n+1)) z (Table.degreeZero t.i) = 0 ↔
      ∃ v : L.Hom X W n, L.comp (show n+(0+1)=n+1 by omega)
        v (actualNativeTestConnectingClass31 t ht) = z := by
  constructor
  · obtain ⟨z,rfl⟩ := (exacts (L.hom Z W) (n+1)).mkQ_surjective z
    intro hz
    rw [Table.degreeZero,L.comp_cls] at hz
    obtain ⟨B,hB⟩ := (nativeTestDual_class_zero_iff21 n (L.zcomp (add_zero (n+1)) z t.i)).mp hz
    let w := actualNativeTest_chooseIdConeLift31 t ht
    obtain ⟨v,P,hP⟩ := nativeTestDual_Z_raw21 t w n z B hB
    refine ⟨cls (L.hom X W) n v,?_⟩
    rw [nativeTestDualConnection_read21 t w ht,L.comp_cls]
    exact (nativeTestDual_class_eq_iff21 n
      (L.zcomp (show n+(0+1)=n+1 by omega) v (nativeTestDualConnectionCycle21 t w)) z).mpr ⟨P,hP⟩
  · rintro ⟨v,rfl⟩
    rw [L.reassocH (show n+(0+1)=n+1 by omega) (add_zero (n+1)) (add_zero (0+1:ℤ))
      (show n+(0+1)=n+1 by omega),nativeTestDual_SI_zero21 t ht,nativeTestDual_comp_zeroRight21]

theorem nativeTestDual_Z_exactAt21 (ht : t.represents) (W : S) {n m : ℤ}
    (e : n+1=m) (z : L.Hom Z W m) :
    L.comp (add_zero m) z (Table.degreeZero t.i) = 0 ↔
      ∃ v : L.Hom X W n, L.comp (show n+(0+1)=m by omega)
        v (actualNativeTestConnectingClass31 t ht) = z := by
  subst m
  exact nativeTestDual_Z_exactSucc21 t ht W n z

#print axioms nativeTestDual_Z_exactAt21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
