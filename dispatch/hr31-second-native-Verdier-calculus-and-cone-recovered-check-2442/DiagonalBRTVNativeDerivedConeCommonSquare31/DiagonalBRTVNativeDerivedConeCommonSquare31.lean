import HigherReconstruction.DiagonalBRTVNativeVerdierClass31
import HigherReconstruction.DiagonalBRTVNativeFirstQuasiReflection31

/-! Two native arrows isomorphic as arrows in the actual first-derived
category have a common *literal* right roof square. Every vertical
leg is a true native quasi-isomorphism, detected by first localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeLeftRoof31 (every_arrow_has_native_left_roof)
universe u
variable {R : Type u} [CommRing R]

theorem nativeQuasi_comp31 {A B C : BoundedCoh R} (f : A ⟶ B) (g : B ⟶ C)
    (hf : (quasiIso R) f) (hg : (quasiIso R) g) : (quasiIso R) (f ≫ g) := by
  apply nativeQuasi_of_qAc_isIso31 R
  letI : IsIso ((qAc R).map f) := qAc_inverts f hf
  letI : IsIso ((qAc R).map g) := qAc_inverts g hg
  rw [Functor.map_comp]
  infer_instance

structure NativeCommonDerivedConeSquare31 {A B C D : BoundedCoh R}
    (f : A ⟶ B) (g : C ⟶ D) where
  X : BoundedCoh R
  Y : BoundedCoh R
  arrow : X ⟶ Y
  frontIn : A ⟶ X
  frontOut : B ⟶ Y
  backIn : C ⟶ X
  backOut : D ⟶ Y
  frontIn_quasi : (quasiIso R) frontIn
  frontOut_quasi : (quasiIso R) frontOut
  backIn_quasi : (quasiIso R) backIn
  backOut_quasi : (quasiIso R) backOut
  frontSquare : (qAc R).map (frontIn ≫ arrow) = (qAc R).map (f ≫ frontOut)
  backSquare : (qAc R).map (backIn ≫ arrow) = (qAc R).map (g ≫ backOut)

theorem nativeCommonDerivedConeSquare_exists31 {A B C D : BoundedCoh R} {f : A ⟶ B} {g : C ⟶ D}
    (e : Arrow.mk ((qAc R).map f) ≅ Arrow.mk ((qAc R).map g)) :
    Nonempty (NativeCommonDerivedConeSquare31 f g) := by
  letI : IsIso e.hom.left := (Arrow.leftFunc.mapIso e).isIso_hom
  letI : IsIso e.hom.right := (Arrow.rightFunc.mapIso e).isIso_hom
  obtain ⟨X,a,c,hc,hleft⟩ := every_arrow_has_native_left_roof (A:=A) (B:=C) e.hom.left
  obtain ⟨Y₀,b,d,hd,hright⟩ := every_arrow_has_native_left_roof (A:=B) (B:=D) e.hom.right
  letI : IsIso ((qAc R).map c) := qAc_inverts c hc
  letI : IsIso ((qAc R).map d) := qAc_inverts d hd
  have ha : (quasiIso R) a := by
    apply nativeQuasi_of_qAc_isIso31 R
    rw [← hleft]
    infer_instance
  have hb : (quasiIso R) b := by
    apply nativeQuasi_of_qAc_isIso31 R
    rw [← hright]
    infer_instance
  let w : (qAc R).obj X ⟶ (qAc R).obj Y₀ :=
    inv ((qAc R).map c) ≫ (qAc R).map g ≫ (qAc R).map d
  obtain ⟨Y,j,u,hu,hj⟩ := every_arrow_has_native_left_roof (A:=X) (B:=Y₀) w
  have hBack : (qAc R).map c ≫ (qAc R).map j =
      (qAc R).map g ≫ (qAc R).map d ≫ (qAc R).map u := by
    rw [← hj]
    simp only [w,Category.assoc,IsIso.hom_inv_id_assoc]
  have hArrow : e.hom.left ≫ (qAc R).map g = (qAc R).map f ≫ e.hom.right := Arrow.w_mk e.hom
  have hFront : (qAc R).map a ≫ (qAc R).map j =
      (qAc R).map f ≫ (qAc R).map b ≫ (qAc R).map u := by
    calc
      _ = (e.hom.left ≫ (qAc R).map c) ≫ (qAc R).map j := by rw [hleft]
      _ = e.hom.left ≫ (qAc R).map g ≫ (qAc R).map d ≫ (qAc R).map u := by
        rw [Category.assoc,hBack]
      _ = (e.hom.left ≫ (qAc R).map g) ≫ ((qAc R).map d ≫ (qAc R).map u) :=
        (Category.assoc _ _ _).symm
      _ = (qAc R).map f ≫ (e.hom.right ≫ (qAc R).map d) ≫ (qAc R).map u := by
        rw [hArrow]
        simp only [Category.assoc]
      _ = _ := by rw [hright]
  exact ⟨⟨X,Y,j,a,b ≫ u,c,d ≫ u,ha,nativeQuasi_comp31 b u hb hu,hc,
    nativeQuasi_comp31 d u hd hu,
    by simpa only [Functor.map_comp] using hFront,
    by simpa only [Functor.map_comp] using hBack⟩⟩

#print axioms nativeQuasi_comp31
#print axioms nativeCommonDerivedConeSquare_exists31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
