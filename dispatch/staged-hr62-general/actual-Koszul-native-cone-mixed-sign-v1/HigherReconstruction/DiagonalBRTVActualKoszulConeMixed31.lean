import HigherReconstruction.DiagonalBRTVActualKoszulConeBase31
import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31

/-! The mixed slot in dh+hd on the actual native K cone vanishes:
strict K-linearity of f relates the two transported terms, with the
opposite sign of ε on the actual +1 shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

theorem nativeKoszulCone_mixed_h31 (f : A ⟶ B) (i : ℤ)
    (x : A.base.cochain.X (i+1)) :
    castComponent B.base (postDegree i (-1))
      (f.val.app (target i (-1)+1) (A.nativeKoszulShiftH31 1 i x)) +
    castComponent B.base (preDegree i (-1))
      (B.action.h (i+1) (f.val.app (i+1) x)) = 0 := by
  let e : target (i+1) (-1) = target i (-1)+1 := by
    simp only [target_eq]
    omega
  change castComponent B.base (postDegree i (-1))
    (f.val.app (target i (-1)+1)
      (degreeSign (P k I) 1 • castComponent A.base e (A.action.h (i+1) x))) + _ = 0
  have hf := f.property (i+1) x
  rw [map_smul,nativeKoszul_chain_app_cast31,hf,map_smul,castComponent_trans,
    show degreeSign (P k I) 1 = -1 by simp [degreeSign],neg_one_smul]
  exact neg_add_cancel _

#print axioms nativeKoszulCone_mixed_h31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
