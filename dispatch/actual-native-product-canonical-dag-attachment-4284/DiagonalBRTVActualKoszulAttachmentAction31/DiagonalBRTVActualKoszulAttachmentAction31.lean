import HigherReconstruction.DiagonalBRTVActualKoszulAttachmentBase31

/-! The actual K action on the triangular attachment retains the
two diagonal epsilon actions. The only cross term in dh+hd is the
literal second column's checked signed compatibility. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B E : KoszulBounded31 F} {f : A ⟶ B} (b : E ⟶ nativeKoszulCone31 f)

def nativeKoszulAttH31 : Homogeneous (nativeKoszulAttBase31 b) (nativeKoszulAttBase31 b) (-1) :=
  fun i => (A.action.h i).prodMap (E.action.h i)

theorem nativeKoszulAtt_h31 (i : ℤ) (x : (nativeKoszulAttBase31 b).cochain.X i) :
    nativeKoszulAttH31 b i x = (A.action.h i x.1,E.action.h i x.2) := rfl

theorem nativeKoszulAtt_hsq31 :
    compose (nativeKoszulAttH31 b) (nativeKoszulAttH31 b) = 0 :=
  nativeKoszulProd_hsq31 A E

theorem nativeKoszulAtt_dh31 :
    delta (-1) (nativeKoszulAttH31 b) = F • idHom (nativeKoszulAttBase31 b) := by
  funext i
  apply LinearMap.ext
  intro x
  have hs : degreeSign (P k I) (-1) = -1 := by simp [degreeSign]
  rw [delta_eval,nativeKoszulAtt_h31,nativeKoszulAtt_d31,nativeKoszulAtt_d31,
    nativeKoszulAtt_h31,nativeKoszulAtt_cast31,nativeKoszulAtt_cast31,hs,neg_one_smul,sub_neg_eq_add]
  apply Prod.ext
  · change castComponent A.base (postDegree i (-1))
      (A.base.cochain.d (target i (-1)) (A.action.h i x.1) +
        nativeKoszulAttSecond31 b (target i (-1)) (E.action.h i x.2)) +
     castComponent A.base (preDegree i (-1))
      (A.action.h (i+1) (A.base.cochain.d i x.1 + nativeKoszulAttSecond31 b i x.2)) = F • x.1
    rw [map_add,map_add,map_add,add_add_add_comm,nativeKoszulAttSecond_hmix31,add_zero]
    have ha : delta (-1) A.action.h i x.1 = F • x.1 :=
      LinearMap.congr_fun (congrFun A.action.dh i) x.1
    simpa only [delta_eval,hs,neg_one_smul,sub_neg_eq_add] using ha
  · change castComponent E.base (postDegree i (-1))
      (E.base.cochain.d (target i (-1)) (E.action.h i x.2)) +
      castComponent E.base (preDegree i (-1))
        (E.action.h (i+1) (E.base.cochain.d i x.2)) = F • x.2
    have he : delta (-1) E.action.h i x.2 = F • x.2 :=
      LinearMap.congr_fun (congrFun E.action.dh i) x.2
    simpa only [delta_eval,hs,neg_one_smul,sub_neg_eq_add] using he

def nativeKoszulAtt31 : KoszulBounded31 F where
  base := nativeKoszulAttBase31 b
  action := ⟨nativeKoszulAttH31 b,nativeKoszulAtt_hsq31 b,nativeKoszulAtt_dh31 b⟩

#print axioms nativeKoszulAtt_hsq31
#print axioms nativeKoszulAtt_dh31
#print axioms nativeKoszulAtt31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
