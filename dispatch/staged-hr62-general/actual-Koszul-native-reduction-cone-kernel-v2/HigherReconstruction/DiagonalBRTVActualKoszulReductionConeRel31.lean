import HigherReconstruction.DiagonalBRTVActualKoszulReductionRel31
import HigherReconstruction.DiagonalBRTVActualKoszulCone31

/-! For the original strict K cone the actual relation kernel is
coordinatewise: rel_B^i × rel_A^{i+1}. The sign on its preceding
ε-column is kept explicitly, so the second coordinate uses −y as
the witness when reversing the equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem nativeKoszulCone_hPrev_read31 (i : ℤ)
    (x : (nativeKoszulCone31 f).base.cochain.X (i+1)) :
    actualKoszulHPrev31 (nativeKoszulCone31 f) i x =
      (actualKoszulHPrev31 B i x.1,-actualKoszulHPrev31 A (i+1) x.2) := by
  change castComponent (nativeKoszulConeBase31 f) (preDegree i (-1))
    (nativeKoszulConeH31 f (i+1) x) = _
  rw [nativeKoszulConeH_app31,nativeKoszulCone_cast31]
  apply Prod.ext
  · rfl
  · let e : target ((i+1)+1) (-1) = target (i+1) (-1)+1 := by simp only [target_eq]; omega
    change castComponent (nativeShift31 A.base 1) (preDegree i (-1))
      (degreeSign (P k I) 1 • castComponent A.base e (A.action.h ((i+1)+1) x.2)) =
      -(castComponent A.base (preDegree (i+1) (-1)) (A.action.h ((i+1)+1) x.2))
    simp only [show degreeSign (P k I) 1 = -1 by simp [degreeSign],
      neg_one_smul,nativeShift31_cast,map_neg,castComponent_trans]
    rfl

theorem nativeKoszulReductionRel_cone_iff31 (i : ℤ)
    (x : (nativeKoszulCone31 f).base.cochain.X i) :
    x ∈ nativeKoszulReductionRel31 (nativeKoszulCone31 f) i ↔
      x.1 ∈ nativeKoszulReductionRel31 B i ∧ x.2 ∈ nativeKoszulReductionRel31 A (i+1) := by
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    change (F • u.1 + (actualKoszulHPrev31 (nativeKoszulCone31 f) i v).1) ∈
        nativeKoszulReductionRel31 B i ∧
      (F • u.2 + (actualKoszulHPrev31 (nativeKoszulCone31 f) i v).2) ∈
        nativeKoszulReductionRel31 A (i+1)
    rw [nativeKoszulCone_hPrev_read31]
    exact ⟨Submodule.add_mem _ (nativeKoszulReductionRel_F31 B i u.1)
      (nativeKoszulReductionRel_hPrev31 B i v.1),
      Submodule.add_mem _ (nativeKoszulReductionRel_F31 A (i+1) u.2)
        (Submodule.neg_mem _ (nativeKoszulReductionRel_hPrev31 A (i+1) v.2))⟩
  · rintro ⟨hB,hA⟩
    obtain ⟨p,hp,q,hq,hx⟩ := Submodule.mem_sup.mp hB
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    obtain ⟨r,hr,t,ht,hy⟩ := Submodule.mem_sup.mp hA
    obtain ⟨a,rfl⟩ := hr
    obtain ⟨b,rfl⟩ := ht
    refine Submodule.mem_sup.mpr ⟨F • (u,a),⟨(u,a),rfl⟩,
      actualKoszulHPrev31 (nativeKoszulCone31 f) i (v,-b),⟨(v,-b),rfl⟩,?_⟩
    rw [nativeKoszulCone_hPrev_read31]
    refine Prod.ext hx ?_
    change F • a + -(actualKoszulHPrev31 A (i+1) (-b)) = x.2
    rw [map_neg,neg_neg]
    exact hy

#print axioms nativeKoszulCone_hPrev_read31
#print axioms nativeKoszulReductionRel_cone_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
