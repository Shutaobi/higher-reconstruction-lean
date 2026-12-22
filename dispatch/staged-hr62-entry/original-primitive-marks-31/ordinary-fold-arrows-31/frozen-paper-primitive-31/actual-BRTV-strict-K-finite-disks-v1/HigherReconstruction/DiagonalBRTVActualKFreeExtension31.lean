import HigherReconstruction.DiagonalBRTVLiteralKFreeCone31
import HigherReconstruction.DiagonalBRTVActualKoszulHPrev31

/-! The actual strict K-linear extension of an ordinary bounded chain
map. The second cone column is the actual target ε-action; the same d
and h are checked, not an action on a substitute model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
open DiagonalTower (Chain)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (C : BoundedCoh (P k I)) (A : KoszulBounded31 F) (g : C ⟶ A.base)
set_option maxRecDepth 4300

def actualKFreeExtensionChain31 : literalKFreeConeBase31 F C ⟶ A.base :=
  (show Chain (literalKFreeConeBase31 F C).cochain A.base.cochain from {
    app i := (g.app i).comp (LinearMap.fst _ _ _) +
      ((actualKoszulHPrev31 A i).comp (g.app (i+1))).comp (LinearMap.snd _ _ _)
    comm i x := by
      change A.base.cochain.d i (g.app i x.1 + actualKoszulHPrev31 A i (g.app (i+1) x.2)) =
        g.app (i+1) (C.cochain.d i x.1 + F • x.2) +
          actualKoszulHPrev31 A (i+1) (g.app (i+1+1) (-C.cochain.d (i+1) x.2))
      have hh := actualKoszulHPrev_dplus31 A i (g.app (i+1) x.2)
      have hd := (eq_sub_iff_add_eq).mpr hh
      rw [map_add,g.comm i x.1,map_add,map_smul,map_neg,map_neg,← g.comm (i+1) x.2,hd]
      abel })

theorem actualKFreeExtensionChain_read31 (i : ℤ)
    (x : (literalKFreeConeBase31 F C).cochain.X i) :
    (actualKFreeExtensionChain31 C A g).app i x =
      g.app i x.1 + actualKoszulHPrev31 A i (g.app (i+1) x.2) := rfl

private theorem actualKFreeBaseChain_cast31 {i j : ℤ} (h : i=j) (x : C.cochain.X i) :
    g.app j (castComponent C h x) = castComponent A.base h (g.app i x) := by
  cases h
  rfl

def actualKFreeExtension31 : literalKFreeCone31 F C ⟶ A :=
  ⟨actualKFreeExtensionChain31 C A g,by
    intro i x
    change g.app (target i (-1)) 0 + actualKoszulHPrev31 A (target i (-1))
      (g.app (target i (-1)+1) (castComponent C (literalKFreeHIndex31 i) x.1)) =
        A.action.h i (g.app i x.1 + actualKoszulHPrev31 A i (g.app (i+1) x.2))
    rw [map_zero,zero_add,actualKFreeBaseChain_cast31,actualKoszulHPrev_at_hIndex31,
      map_add,actualKoszulHPrev_h_zero31,add_zero]⟩

theorem actualKFreeExtension_onto31 (h : ∀ i, Function.Surjective (g.app i)) (i : ℤ) :
    Function.Surjective ((actualKFreeExtension31 C A g).val.app i) := by
  intro y
  obtain ⟨z,hz⟩ := h i y
  refine ⟨(z,0),?_⟩
  change g.app i z + actualKoszulHPrev31 A i (g.app (i+1) 0) = y
  rw [map_zero,map_zero,add_zero,hz]

#print axioms actualKFreeExtensionChain31
#print axioms actualKFreeExtensionChain_read31
#print axioms actualKFreeExtension31
#print axioms actualKFreeExtension_onto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
