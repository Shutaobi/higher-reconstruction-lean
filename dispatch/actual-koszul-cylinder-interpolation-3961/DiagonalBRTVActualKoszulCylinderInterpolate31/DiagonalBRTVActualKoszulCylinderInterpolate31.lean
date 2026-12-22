import HigherReconstruction.DiagonalBRTVActualKoszulCylinder31
import HigherReconstruction.DiagonalBRTVActualKoszulCylinderSigns31

/-! A strict K-linear degree -1 homotopy is a genuine morphism out
of the fixed finite cylinder. Thus homotopic bounded K-maps agree
in the actual native first derived category. The cone and projection
are not supplied as extra assumptions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}
variable (f g : A ⟶ B) (η : Homogeneous A.base B.base (-1))
variable (hD : ∀ i (x : A.base.cochain.X i), delta (-1) η i x = f.val.app i x - g.val.app i x)
variable (hH : ∀ i (x : A.base.cochain.X i), η (target i (-1)) (A.action.h i x) =
  -B.action.h (target i (-1)) (η i x))

def nativeKoszulHomotopyConeMap31 : nativeKoszulCone31 (𝟙 A) ⟶ B :=
  ⟨⟨fun i =>
      ((f.val.app i - g.val.app i).comp (LinearMap.fst _ _ _)) +
      ((nativeNegativeFromShift31 η i).comp (LinearMap.snd _ _ _)),
    fun i x => by
      change B.base.cochain.d i (f.val.app i x.1 - g.val.app i x.1 +
          nativeNegativeFromShift31 η i x.2) =
        f.val.app (i+1) (A.base.cochain.d i x.1+x.2) -
          g.val.app (i+1) (A.base.cochain.d i x.1+x.2) +
          nativeNegativeFromShift31 η (i+1) (-(A.base.cochain.d (i+1) x.2))
      have hd := eq_sub_of_add_eq (nativeNegativeFromShift_d31 η f g hD i x.2)
      rw [map_add,map_sub,f.val.comm,g.val.comm,map_add,map_add,map_neg,hd]
      abel⟩,
    fun i x => by
      change f.val.app (target i (-1)) (A.action.h i x.1) -
          g.val.app (target i (-1)) (A.action.h i x.1) +
          nativeNegativeFromShift31 η (target i (-1)) (A.nativeKoszulShiftH31 1 i x.2) =
        B.action.h i (f.val.app i x.1 - g.val.app i x.1 + nativeNegativeFromShift31 η i x.2)
      rw [f.property,g.property,nativeNegativeFromShift_h31 η hH,map_add,map_sub]⟩

def nativeKoszulCylInterpolate31 : nativeKoszulCyl31 A ⟶ B :=
  nativeKoszulAdd31 ((nativeKoszulProd_fst31 A (nativeKoszulCone31 (𝟙 A))) ≫ g)
    ((nativeKoszulProd_snd31 A (nativeKoszulCone31 (𝟙 A))) ≫ nativeKoszulHomotopyConeMap31 f g η hD hH)

theorem nativeKoszulCylInterpolate_in0_31 :
    nativeKoszulCylIn0_31 A ≫ nativeKoszulCylInterpolate31 f g η hD hH = g := by
  apply hom_ext31
  intro i x
  change g.val.app i x + (f.val.app i 0 - g.val.app i 0 + nativeNegativeFromShift31 η i 0) =
    g.val.app i x
  simp

theorem nativeKoszulCylInterpolate_in1_31 :
    nativeKoszulCylIn1_31 A ≫ nativeKoszulCylInterpolate31 f g η hD hH = f := by
  apply hom_ext31
  intro i x
  change g.val.app i x + (f.val.app i x - g.val.app i x + nativeNegativeFromShift31 η i 0) =
    f.val.app i x
  rw [map_zero,add_zero]
  abel

include η hD hH in
theorem nativeKoszul_homotopic_eq_after_q31 : (q31 F).map f = (q31 F).map g := by
  have h := congrArg (fun v : (q31 F).obj A ⟶ (q31 F).obj (nativeKoszulCyl31 A) =>
    v ≫ (q31 F).map (nativeKoszulCylInterpolate31 f g η hD hH))
      (nativeKoszulCylIns_equal_after_q31 A)
  have h' : (q31 F).map (nativeKoszulCylIn0_31 A) ≫
      (q31 F).map (nativeKoszulCylInterpolate31 f g η hD hH) =
    (q31 F).map (nativeKoszulCylIn1_31 A) ≫
      (q31 F).map (nativeKoszulCylInterpolate31 f g η hD hH) := h
  rw [← (q31 F).map_comp,← (q31 F).map_comp,
    nativeKoszulCylInterpolate_in0_31,nativeKoszulCylInterpolate_in1_31] at h'
  exact h'.symm

#print axioms nativeKoszulHomotopyConeMap31
#print axioms nativeKoszulCylInterpolate_in0_31
#print axioms nativeKoszulCylInterpolate_in1_31
#print axioms nativeKoszul_homotopic_eq_after_q31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
