import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31

/-! Strict pre- and postcomposition preserve the actual negative
K-linear homotopy, its signed differential, and its anti-ε relation.
The new witnesses use the original chain maps (not merely H0 classes). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B C : KoszulBounded31 F}

theorem nativeKoszulHomotopy_compLeft31 (u : A ⟶ B) {f g : B ⟶ C}
    (h : nativeKoszulHomotopyRel31 F f g) : nativeKoszulHomotopyRel31 F (u ≫ f) (u ≫ g) := by
  obtain ⟨η,hd,hh⟩ := h
  let τ : Homogeneous A.base C.base (-1) := fun i => (η i).comp (u.val.app i)
  refine ⟨τ,?_,?_⟩
  · intro i x
    have hp := hd i (u.val.app i x)
    rw [delta_eval] at hp ⊢
    change castComponent C.base (postDegree i (-1))
        (C.base.cochain.d (target i (-1)) (η i (u.val.app i x))) -
      degreeSign (P k I) (-1) • castComponent C.base (preDegree i (-1))
        (η (i+1) (u.val.app (i+1) (A.base.cochain.d i x))) =
      f.val.app i (u.val.app i x) - g.val.app i (u.val.app i x)
    rw [← u.val.comm i x]
    exact hp
  · intro i x
    change η (target i (-1)) (u.val.app (target i (-1)) (A.action.h i x)) =
      -C.action.h (target i (-1)) (η i (u.val.app i x))
    rw [u.property,hh]

theorem nativeKoszulHomotopy_compRight31 (u : B ⟶ C) {f g : A ⟶ B}
    (h : nativeKoszulHomotopyRel31 F f g) : nativeKoszulHomotopyRel31 F (f ≫ u) (g ≫ u) := by
  obtain ⟨η,hd,hh⟩ := h
  let τ : Homogeneous A.base C.base (-1) := fun i => (u.val.app (target i (-1))).comp (η i)
  refine ⟨τ,?_,?_⟩
  · intro i x
    let e₀ : target i (-1)+1=i := postDegree i (-1)
    let e₁ : target (i+1) (-1)=i := preDegree i (-1)
    have h₀ : castComponent C.base e₀ (C.base.cochain.d (target i (-1))
        (u.val.app (target i (-1)) (η i x))) =
      u.val.app i (castComponent B.base e₀ (B.base.cochain.d (target i (-1)) (η i x))) :=
      (congrArg (castComponent C.base e₀) (u.val.comm (target i (-1)) (η i x))).trans
        (nativeKoszul_chain_app_cast31 u e₀ (B.base.cochain.d (target i (-1)) (η i x))).symm
    have h₁ : castComponent C.base e₁ (u.val.app (target (i+1) (-1))
        (η (i+1) (A.base.cochain.d i x))) =
      u.val.app i (castComponent B.base e₁ (η (i+1) (A.base.cochain.d i x))) :=
      (nativeKoszul_chain_app_cast31 u e₁ (η (i+1) (A.base.cochain.d i x))).symm
    change castComponent C.base e₀
        (C.base.cochain.d (target i (-1)) (u.val.app (target i (-1)) (η i x))) -
      degreeSign (P k I) (-1) • castComponent C.base e₁
        (u.val.app (target (i+1) (-1)) (η (i+1) (A.base.cochain.d i x))) =
      u.val.app i (f.val.app i x) - u.val.app i (g.val.app i x)
    rw [h₀,h₁,← map_smul,← map_sub,← map_sub]
    exact congrArg (u.val.app i) (hd i x)
  · intro i x
    change u.val.app (target (target i (-1)) (-1)) (η (target i (-1)) (A.action.h i x)) =
      -C.action.h (target i (-1)) (u.val.app (target i (-1)) (η i x))
    rw [hh,map_neg,u.property]

#print axioms nativeKoszulHomotopy_compLeft31
#print axioms nativeKoszulHomotopy_compRight31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
