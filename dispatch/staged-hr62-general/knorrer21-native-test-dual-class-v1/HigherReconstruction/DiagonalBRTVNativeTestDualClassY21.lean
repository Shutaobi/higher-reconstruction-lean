import HigherReconstruction.DiagonalBRTVNativeTestDualRawY31
import HigherReconstruction.DiagonalBRTVNativeTestDualConsecutive21

/-! The exact contravariant Y row of the actual H* triangle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls exacts)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

theorem nativeTestDual_Y_exactSucc21 (ht : t.represents) (W : S) (n : ℤ)
    (v : L.Hom Y W (n+1)) :
    L.comp (add_zero (n+1)) v (Table.degreeZero t.f) = 0 ↔
      ∃ z : L.Hom Z W (n+1), L.comp (add_zero (n+1)) z (Table.degreeZero t.i) = v := by
  constructor
  · obtain ⟨v,rfl⟩ := (exacts (L.hom Y W) (n+1)).mkQ_surjective v
    intro hv
    rw [Table.degreeZero,L.comp_cls] at hv
    obtain ⟨A,hA⟩ := (nativeTestDual_class_zero_iff21 n (L.zcomp (add_zero (n+1)) v t.f)).mp hv
    let w := actualNativeTest_chooseIdConeLift31 t ht
    obtain ⟨y⟩ := nativeTestDualYCoords_exists21 t w ht
    obtain ⟨z,P,hP⟩ := nativeTestDual_Y_raw21 t w y n v A hA
    refine ⟨cls (L.hom Z W) (n+1) z,?_⟩
    rw [Table.degreeZero,L.comp_cls]
    exact (nativeTestDual_class_eq_iff21 n (L.zcomp (add_zero (n+1)) z t.i) v).mpr ⟨P,hP⟩
  · rintro ⟨z,rfl⟩
    rw [L.reassocH (add_zero (n+1)) (add_zero (n+1)) (zero_add (0:ℤ)) (add_zero (n+1)),
      nativeTestDual_IF_zero21 t ht,nativeTestDual_comp_zeroRight21]

theorem nativeTestDual_Y_exact21 (ht : t.represents) (W : S) (n : ℤ) (v : L.Hom Y W n) :
    L.comp (add_zero n) v (Table.degreeZero t.f) = 0 ↔
      ∃ z : L.Hom Z W n, L.comp (add_zero n) z (Table.degreeZero t.i) = v := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, m+1=n := ⟨n-1,by omega⟩
  exact nativeTestDual_Y_exactSucc21 t ht W m v

#print axioms nativeTestDual_Y_exact21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
