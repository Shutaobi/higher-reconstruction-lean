import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31

/-! Reflexivity, symmetry, and transitivity of actual signed K homotopy
for parallel maps. The witnesses are the zero, negative, and sum of
the genuine degree −1 anti-ε operators. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}

private theorem koszulDeltaZero31 (i : ℤ) (x : A.base.cochain.X i) :
    delta (-1) (0 : Homogeneous A.base B.base (-1)) i x = 0 := by
  rw [delta_eval]
  change castComponent B.base (postDegree i (-1)) (B.base.cochain.d (target i (-1)) 0) -
    degreeSign (P k I) (-1) • castComponent B.base (preDegree i (-1)) 0 = 0
  simp

private theorem koszulDeltaNeg31 (η : Homogeneous A.base B.base (-1))
    (i : ℤ) (x : A.base.cochain.X i) :
    delta (-1) (-η) i x = -delta (-1) η i x := by
  rw [delta_eval,delta_eval]
  change castComponent B.base (postDegree i (-1))
      (B.base.cochain.d (target i (-1)) (-(η i x))) -
    degreeSign (P k I) (-1) • castComponent B.base (preDegree i (-1))
      (-(η (i+1) (A.base.cochain.d i x))) = _
  simp only [map_neg,smul_neg]
  abel

private theorem koszulDeltaAdd31 (η τ : Homogeneous A.base B.base (-1))
    (i : ℤ) (x : A.base.cochain.X i) :
    delta (-1) (η+τ) i x = delta (-1) η i x + delta (-1) τ i x := by
  rw [delta_eval,delta_eval,delta_eval]
  change castComponent B.base (postDegree i (-1))
    (B.base.cochain.d (target i (-1)) (η i x + τ i x)) -
      degreeSign (P k I) (-1) • castComponent B.base (preDegree i (-1))
        (η (i+1) (A.base.cochain.d i x) + τ (i+1) (A.base.cochain.d i x)) = _
  simp only [map_add,smul_add]
  abel

theorem nativeKoszulHomotopy_refl31 (f : A ⟶ B) : nativeKoszulHomotopyRel31 F f f := by
  refine ⟨0,?_,?_⟩
  · intro i x
    change delta (-1) (0 : Homogeneous A.base B.base (-1)) i x = f.val.app i x-f.val.app i x
    rw [koszulDeltaZero31,sub_self]
  · intro i x
    change 0 = -B.action.h (target i (-1)) 0
    simp

theorem nativeKoszulHomotopy_symm31 {f g : A ⟶ B}
    (h : nativeKoszulHomotopyRel31 F f g) : nativeKoszulHomotopyRel31 F g f := by
  obtain ⟨η,hd,hh⟩ := h
  refine ⟨-η,?_,?_⟩
  · intro i x
    rw [koszulDeltaNeg31,hd,neg_sub]
  · intro i x
    change -(η (target i (-1)) (A.action.h i x)) = -B.action.h (target i (-1)) (-(η i x))
    rw [hh,map_neg]

theorem nativeKoszulHomotopy_trans31 {f g h : A ⟶ B}
    (h₀ : nativeKoszulHomotopyRel31 F f g) (h₁ : nativeKoszulHomotopyRel31 F g h) :
    nativeKoszulHomotopyRel31 F f h := by
  obtain ⟨η,hd,hh⟩ := h₀
  obtain ⟨τ,td,th⟩ := h₁
  refine ⟨η+τ,?_,?_⟩
  · intro i x
    rw [koszulDeltaAdd31,hd,td]
    abel
  · intro i x
    change η (target i (-1)) (A.action.h i x) + τ (target i (-1)) (A.action.h i x) =
      -B.action.h (target i (-1)) (η i x+τ i x)
    rw [hh,th,map_add,neg_add]

#print axioms nativeKoszulHomotopy_refl31
#print axioms nativeKoszulHomotopy_symm31
#print axioms nativeKoszulHomotopy_trans31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
