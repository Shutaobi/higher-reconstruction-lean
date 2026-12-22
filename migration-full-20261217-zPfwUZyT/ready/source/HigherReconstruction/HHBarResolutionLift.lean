import HigherReconstruction.HHBarResolutionCone

/-!
# §4: chain-level lift and homotopy uniqueness across independent resolutions

A lift is a chain map over the augmented module *up to a displayed
right-Q-linear homotopy*. Requiring literal equality of augmentations
would be stronger than the K-projectivity hypothesis used here.
Both existence and uniqueness are proved by solving equations into
the actual acyclic cone of the target augmentation.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


namespace Resolution
variable (D E : Resolution P U)

structure Lift where
  map : D.X →ₗ[k] E.X
  right : ∀ x q, map (D.dg.action.act q x) = E.dg.action.act q (map x)
  grade : ∀ i x, x ∈ D.dg.weight i → map x ∈ E.dg.weight i
  chain : ∀ x, E.dg.δ (map x) = map (D.dg.δ x)
  aux : D.X →ₗ[k] S
  auxRight : ∀ x q, aux (D.dg.action.act q x) = U.act (P.π q) (aux x)
  auxGrade : ∀ i x, x ∈ D.dg.weight i → aux x ∈ (concentrated P U).weight (i-1)
  over : ∀ x, E.ε (map x) + aux (D.dg.δ x) = D.ε x

noncomputable def identity : Lift D D where
  map := LinearMap.id
  right _ _ := rfl
  grade _ _ h := h
  chain _ := rfl
  aux := 0
  auxRight _ _ := (map_zero _).symm
  auxGrade _ _ _ := Submodule.zero_mem _
  over _ := add_zero _

namespace Lift
variable {D E} {L : Resolution P U}

noncomputable def thenMap (f : Lift D E) (g : Lift E L) : Lift D L where
  map := g.map.comp f.map
  right x q := by rw [LinearMap.comp_apply,f.right,g.right,LinearMap.comp_apply]
  grade i x hx := g.grade i _ (f.grade i x hx)
  chain x := by rw [LinearMap.comp_apply,g.chain,f.chain,LinearMap.comp_apply]
  aux := g.aux.comp f.map + f.aux
  auxRight x q := by
    rw [LinearMap.add_apply,LinearMap.comp_apply,f.right,g.auxRight,f.auxRight,
      LinearMap.add_apply,LinearMap.comp_apply,map_add]
  auxGrade i x hx := Submodule.add_mem _ (g.auxGrade i _ (f.grade i x hx)) (f.auxGrade i x hx)
  over x := by
    rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.comp_apply,← f.chain,
      ← add_assoc,g.over,f.over]

end Lift

theorem exists_lift : Nonempty (Lift D E) := by
  let F := D.ε.prod (0 : D.X →ₗ[k] E.X)
  have hF : D.dg.GrMap E.cone 0 F := by
    constructor
    · intro x q
      change (D.ε (D.dg.action.act q x), (0:E.X)) =
        (U.act (P.π q) (D.ε x),E.dg.action.act q 0)
      rw [D.ε_act,map_zero]
    · intro i x hx
      rw [add_zero]
      exact ⟨D.ε_grade hx,Submodule.zero_mem _⟩
  have cl (x) : E.cone.δ (F x) = koszulSign k 0 • F (D.dg.δ x) := by
    rw [sign_zero,one_smul]
    change (E.ε 0, -E.dg.δ 0) = (D.ε (D.dg.δ x), (0:E.X))
    rw [map_zero,map_zero,neg_zero,D.chain]
  obtain ⟨G,hG,eq⟩ := D.projective _ E.cone E.cone_acyclic 0 F hF cl
  have he (x : D.X) :
      (E.ε (G x).2 + (G (D.dg.δ x)).1, -E.dg.δ (G x).2 + (G (D.dg.δ x)).2) =
          (D.ε x,(0:E.X)) := by
    have e := eq x
    rw [show (0:ℤ)-1 = -1 by omega,sign_neg_one,neg_smul,one_smul,sub_neg_eq_add] at e
    exact e
  refine ⟨⟨(LinearMap.snd k S E.X).comp G,?_,?_,?_,(LinearMap.fst k S E.X).comp G,
    ?_,?_,?_⟩⟩
  · intro x q; exact congrArg Prod.snd (hG.1 x q)
  · intro i x hx
    have h := ((E.cone_grade _ _).mp (hG.2 i x hx)).2
    rwa [show i+(0-1)+1=i by omega] at h
  · intro x
    exact neg_add_eq_zero.mp (Prod.mk.inj (he x)).2
  · intro x q; exact congrArg Prod.fst (hG.1 x q)
  · intro i x hx
    have h := ((E.cone_grade _ _).mp (hG.2 i x hx)).1
    rwa [show i+(0-1)=i-1 by omega] at h
  · intro x; exact (Prod.mk.inj (he x)).1

noncomputable def compare : Lift D E := Classical.choice (exists_lift D E)

namespace Lift
variable {D E}

theorem homotopic (f g : Lift D E) :
    ∃ H : D.X →ₗ[k] E.X, D.dg.GrMap E.dg (-1) H ∧
      ∀ x, E.dg.δ (H x) + H (D.dg.δ x) = f.map x - g.map x := by
  let F := (g.aux-f.aux).prod (g.map-f.map)
  have hF : D.dg.GrMap E.cone (-1) F := by
    constructor
    · intro x q
      rw [cone_action]
      simp only [F,LinearMap.prod_apply,Pi.prod,LinearMap.sub_apply,g.right,f.right,
        g.auxRight,f.auxRight,map_sub]
    · intro i x hx
      rw [cone_grade,show i+(-1)=i-1 by omega,sub_add_cancel]
      exact ⟨Submodule.sub_mem _ (g.auxGrade i x hx) (f.auxGrade i x hx),
        Submodule.sub_mem _ (g.grade i x hx) (f.grade i x hx)⟩
  have cl (x) : E.cone.δ (F x) = koszulSign k (-1) • F (D.dg.δ x) := by
    rw [cone_δ,sign_neg_one,neg_smul,one_smul]
    apply Prod.ext
    · change E.ε (g.map x - f.map x) = -(g.aux (D.dg.δ x) - f.aux (D.dg.δ x))
      rw [map_sub,eq_sub_of_add_eq (g.over x),eq_sub_of_add_eq (f.over x)]
      abel
    · change -E.dg.δ (g.map x - f.map x) = -(g.map (D.dg.δ x) - f.map (D.dg.δ x))
      rw [map_sub,g.chain,f.chain]
  obtain ⟨G,hG,eq⟩ := D.projective _ E.cone E.cone_acyclic (-1) F hF cl
  refine ⟨(LinearMap.snd k S E.X).comp G,⟨?_,?_⟩,?_⟩
  · intro x q; exact congrArg Prod.snd (hG.1 x q)
  · intro i x hx
    have h := ((E.cone_grade _ _).mp (hG.2 i x hx)).2
    rwa [show i+(-1-1)+1=i+(-1) by omega] at h
  · intro x
    have e := eq x
    have sign : koszulSign k (-1-1) = 1 := by
      rw [show (-1:ℤ)-1=0+2*(-1) by omega,sign_even,sign_zero]
    rw [sign,one_smul] at e
    have h : -E.dg.δ (G x).2 - (G (D.dg.δ x)).2 = g.map x - f.map x := congrArg Prod.snd e
    change E.dg.δ (G x).2 + (G (D.dg.δ x)).2 = f.map x - g.map x
    rw [← neg_sub (g.map x) (f.map x),← h]
    abel

end Lift
#print axioms exists_lift
#print axioms Lift.homotopic
end Resolution
end HigherReconstruction.HHBarMap

