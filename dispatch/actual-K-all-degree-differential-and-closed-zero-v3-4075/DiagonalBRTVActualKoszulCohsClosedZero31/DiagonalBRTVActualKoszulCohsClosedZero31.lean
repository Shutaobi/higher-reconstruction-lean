import HigherReconstruction.DiagonalBRTVActualKoszulGradedHom31

/-! Closed degree zero of the all-degree signed space is exactly the
original strict category, on both directions and the very same
native representatives. This is not a comparison only of labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

private theorem actualCohsZero_pre_read31 (f : Homogeneous A.base B.base 0)
    (i : ℤ) (x : A.base.cochain.X i) :
    regrade (show (-1:ℤ)+0=0+(-1) by decide) (compose f A.action.h) i x =
      f (target i (-1)) (A.action.h i x) := rfl

private theorem actualCohsZero_post_read31 (f : Homogeneous A.base B.base 0)
    (i : ℤ) (x : A.base.cochain.X i) :
    compose B.action.h f i x = B.action.h i (f i x) := rfl

theorem actualKoszulCohsHomZero_mem31 (f : Homogeneous A.base B.base 0) :
    f ∈ actualKoszulCohsHom31 A B 0 ↔ ∀ (i : ℤ) (x : A.base.cochain.X i),
      f (target i (-1)) (A.action.h i x) = B.action.h i (f i x) := by
  rw [actualKoszulCohsHom_mem31,show degreeSign (P k I) 0 = 1 by simp [degreeSign],one_smul]
  constructor
  · intro e i x
    exact (actualCohsZero_pre_read31 f i x).symm.trans
      ((LinearMap.congr_fun (congrFun e i) x).trans (actualCohsZero_post_read31 f i x))
  · intro e
    funext i
    apply LinearMap.ext
    intro x
    exact (actualCohsZero_pre_read31 f i x).trans
      ((e i x).trans (actualCohsZero_post_read31 f i x).symm)

abbrev actualKoszulCohsClosedZero31 (A B : KoszulBounded31 F) :=
  {f : actualKoszulCohsHom31 A B 0 // delta 0 f.val = 0}

def actualKoszulCohsClosedZeroEquiv31 (A B : KoszulBounded31 F) :
    (A ⟶ B) ≃ actualKoszulCohsClosedZero31 A B where
  toFun g :=
    let f := nativeCycles A.base B.base g.val
    ⟨⟨f.val,(actualKoszulCohsHomZero_mem31 f.val).mpr g.property⟩,f.property⟩
  invFun f :=
    ⟨(nativeCycles A.base B.base).symm ⟨f.val.val,f.property⟩,
      (actualKoszulCohsHomZero_mem31 f.val.val).mp f.val.property⟩
  left_inv g := Subtype.ext ((nativeCycles A.base B.base).symm_apply_apply g.val)
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    let z : {g : Homogeneous A.base B.base 0 // delta 0 g = 0} := ⟨f.val.val,f.property⟩
    change ((nativeCycles A.base B.base) ((nativeCycles A.base B.base).symm z)).val = z.val
    exact congrArg (fun g : {g : Homogeneous A.base B.base 0 // delta 0 g = 0} => g.val)
      ((nativeCycles A.base B.base).apply_symm_apply z)

theorem actualKoszulCohsClosedZeroEquiv_read31 (g : A ⟶ B)
    (i : ℤ) (x : A.base.cochain.X i) :
    ((actualKoszulCohsClosedZeroEquiv31 A B) g).val.val i x = g.val.app i x := rfl

#print axioms actualKoszulCohsHomZero_mem31
#print axioms actualKoszulCohsClosedZeroEquiv31
#print axioms actualKoszulCohsClosedZeroEquiv_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
