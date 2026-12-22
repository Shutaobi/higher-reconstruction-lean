import HigherReconstruction.DiagonalBRTVActualKoszulHPrev31
import HigherReconstruction.DiagonalBRTVActualKoszulConeBase31

/-! The literal coefficient reduction for the original strict bounded
K(P,F)-module uses the relations F X^i and ε X^{i+1} in each existing
degree. Its differential and every strict arrow preserve these exact
relations. This file does not assume that the reduction unit is quasi. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

abbrev nativeKoszulReductionFMap31 (A : KoszulBounded31 F) (i : ℤ) :
    A.base.cochain.X i →ₗ[P k I] A.base.cochain.X i :=
  F • LinearMap.id

def nativeKoszulReductionRel31 (A : KoszulBounded31 F) (i : ℤ) :
    Submodule (P k I) (A.base.cochain.X i) :=
  LinearMap.range (nativeKoszulReductionFMap31 A i) ⊔ LinearMap.range (actualKoszulHPrev31 A i)

theorem nativeKoszulReductionRel_F31 (A : KoszulBounded31 F) (i : ℤ) (x : A.base.cochain.X i) :
    F • x ∈ nativeKoszulReductionRel31 A i :=
  (show LinearMap.range (nativeKoszulReductionFMap31 A i) ≤ nativeKoszulReductionRel31 A i from le_sup_left)
    ⟨x,rfl⟩

theorem nativeKoszulReductionRel_hPrev31 (A : KoszulBounded31 F) (i : ℤ)
    (y : A.base.cochain.X (i+1)) : actualKoszulHPrev31 A i y ∈ nativeKoszulReductionRel31 A i :=
  (show LinearMap.range (actualKoszulHPrev31 A i) ≤ nativeKoszulReductionRel31 A i from le_sup_right)
    ⟨y,rfl⟩

theorem nativeKoszulReductionRel_h31 (A : KoszulBounded31 F) (i : ℤ) (x : A.base.cochain.X i) :
    A.action.h i x ∈ nativeKoszulReductionRel31 A (target i (-1)) := by
  let e : i = target i (-1)+1 := by rw [target_eq]; omega
  exact (actualKoszulHPrev_at_hIndex31 A i e x) ▸
    (nativeKoszulReductionRel_hPrev31 A (target i (-1)) (castComponent A.base e x))

theorem nativeKoszulReductionRel_d31 (A : KoszulBounded31 F) (i : ℤ) {x : A.base.cochain.X i}
    (hx : x ∈ nativeKoszulReductionRel31 A i) :
    A.base.cochain.d i x ∈ nativeKoszulReductionRel31 A (i+1) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  change A.base.cochain.d i (F • u + actualKoszulHPrev31 A i v) ∈ _
  have h :
      A.base.cochain.d i (actualKoszulHPrev31 A i v) =
        F • v - actualKoszulHPrev31 A (i+1) (A.base.cochain.d (i+1) v) :=
    (eq_sub_iff_add_eq).mpr (actualKoszulHPrev_dplus31 A i v)
  rw [map_add,map_smul,h]
  exact Submodule.add_mem _ (nativeKoszulReductionRel_F31 A (i+1) (A.base.cochain.d i u))
    (Submodule.sub_mem _ (nativeKoszulReductionRel_F31 A (i+1) v)
      (nativeKoszulReductionRel_hPrev31 A (i+1) (A.base.cochain.d (i+1) v)))

theorem nativeKoszulChain_hPrev31 {A B : KoszulBounded31 F} (f : A ⟶ B) (i : ℤ)
    (y : A.base.cochain.X (i+1)) :
    f.val.app i (actualKoszulHPrev31 A i y) = actualKoszulHPrev31 B i (f.val.app (i+1) y) := by
  change f.val.app i (castComponent A.base (preDegree i (-1)) (A.action.h (i+1) y)) =
    castComponent B.base (preDegree i (-1)) (B.action.h (i+1) (f.val.app (i+1) y))
  let e : target (i+1) (-1)=i := preDegree i (-1)
  exact (nativeKoszul_chain_app_cast31 f e (A.action.h (i+1) y)).trans
    (congrArg (castComponent B.base e) (f.property (i+1) y))

theorem nativeKoszulReductionRel_map31 {A B : KoszulBounded31 F} (f : A ⟶ B) (i : ℤ)
    {x : A.base.cochain.X i} (hx : x ∈ nativeKoszulReductionRel31 A i) :
    f.val.app i x ∈ nativeKoszulReductionRel31 B i := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  change f.val.app i (F • u + actualKoszulHPrev31 A i v) ∈ _
  rw [map_add,map_smul,nativeKoszulChain_hPrev31]
  exact Submodule.add_mem _ (nativeKoszulReductionRel_F31 B i (f.val.app i u))
    (nativeKoszulReductionRel_hPrev31 B i (f.val.app (i+1) v))

#print axioms nativeKoszulReductionRel_F31
#print axioms nativeKoszulReductionRel_h31
#print axioms nativeKoszulReductionRel_d31
#print axioms nativeKoszulReductionRel_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
