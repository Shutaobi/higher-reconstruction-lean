import HigherReconstruction.DiagonalBRTVActualKoszulConeMixed31

/-! Lift the existing bounded native chain cone of a strict K-map
to the actual K category using the two genuine diagonal ε-actions.
The shifted h has its opposite sign, so the only mixed term is the
strict K-linearity of the given arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

def nativeKoszulConeH31 : Homogeneous (nativeKoszulConeBase31 f) (nativeKoszulConeBase31 f) (-1) :=
  fun i => (B.action.h i).prodMap (A.nativeKoszulShiftH31 1 i)

theorem nativeKoszulConeH_app31 (i : ℤ) (x : (nativeKoszulConeBase31 f).cochain.X i) :
    nativeKoszulConeH31 f i x = (B.action.h i x.1,A.nativeKoszulShiftH31 1 i x.2) := rfl

theorem nativeKoszulCone_hsq31 : compose (nativeKoszulConeH31 f) (nativeKoszulConeH31 f) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  rw [compose_eval,nativeKoszulConeH_app31,nativeKoszulConeH_app31,nativeKoszulCone_cast31]
  apply Prod.ext
  · exact LinearMap.congr_fun (congrFun B.action.hsq i) x.1
  · exact LinearMap.congr_fun (congrFun (A.nativeKoszulShift_hsq31 1) i) x.2

private theorem nativeConeNegOne31 : degreeSign (P k I) (-1) = -1 := by
  simp [degreeSign]

theorem nativeKoszulCone_dh31 :
    delta (-1) (nativeKoszulConeH31 f) = F • idHom (nativeKoszulConeBase31 f) := by
  funext i
  apply LinearMap.ext
  intro x
  rw [delta_eval,nativeKoszulConeH_app31,nativeKoszulCone_d31,nativeKoszulCone_d31,
    nativeKoszulConeH_app31,nativeKoszulCone_cast31,nativeKoszulCone_cast31,
    nativeConeNegOne31,neg_one_smul,sub_neg_eq_add]
  apply Prod.ext
  · change castComponent B.base (postDegree i (-1))
      (B.base.cochain.d (target i (-1)) (B.action.h i x.1) +
        f.val.app (target i (-1)+1) (A.nativeKoszulShiftH31 1 i x.2)) +
      castComponent B.base (preDegree i (-1))
        (B.action.h (i+1) (B.base.cochain.d i x.1 + f.val.app (i+1) x.2)) = F • x.1
    rw [map_add,map_add,map_add,add_add_add_comm,nativeKoszulCone_mixed_h31,add_zero]
    have h : delta (-1) B.action.h i x.1 = F • x.1 :=
      LinearMap.congr_fun (congrFun B.action.dh i) x.1
    simpa only [delta_eval,nativeConeNegOne31,neg_one_smul,sub_neg_eq_add] using h
  · change castComponent (nativeShift31 A.base 1) (postDegree i (-1))
      ((nativeShift31 A.base 1).cochain.d (target i (-1))
        (A.nativeKoszulShiftH31 1 i x.2)) +
      castComponent (nativeShift31 A.base 1) (preDegree i (-1))
        (A.nativeKoszulShiftH31 1 (i+1) ((nativeShift31 A.base 1).cochain.d i x.2)) = F • x.2
    have h : delta (-1) (A.nativeKoszulShiftH31 1) i x.2 = F • x.2 :=
      LinearMap.congr_fun (congrFun (A.nativeKoszulShift_dh31 1) i) x.2
    simpa only [delta_eval,nativeConeNegOne31,neg_one_smul,sub_neg_eq_add] using h

def nativeKoszulCone31 : KoszulBounded31 F where
  base := nativeKoszulConeBase31 f
  action := ⟨nativeKoszulConeH31 f,nativeKoszulCone_hsq31 f,nativeKoszulCone_dh31 f⟩

#print axioms nativeKoszulConeH_app31
#print axioms nativeKoszulCone_hsq31
#print axioms nativeKoszulCone_dh31
#print axioms nativeKoszulCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
