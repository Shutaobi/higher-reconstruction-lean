import HigherReconstruction.HHBCQuasi
/-!
## Independence of the auxiliary comparison

The comparison from a nonpositive resolution actually covers the identity
of the augmented module on the nose. This is not asserted for an arbitrary
unbounded source resolution. A second use of the pulled cone then gives
a right-linear homotopy between any two such comparisons.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ A Q R B I S T X Y Z : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T]

namespace Comparison
variable {j : Arrow D P} {q : R →ₐ[k] A} {U : RightAct k A S}
  {E : Resolution D (inflate q U)} {F : Resolution P U}
  (f g : Comparison j E F)

theorem on_augmentation (vanish : E.dg.weight 1 = ⊥) : F.ε.comp f.map = E.ε := by
  apply E.ext_grade
  intro i x hx
  rw [LinearMap.comp_apply]
  by_cases hi : i = 0
  · subst i
    apply f.over
    have m := E.dg.δ_grade 0 x hx
    rwa [zero_add,vanish,Submodule.mem_bot] at m
  · have z := E.ε_grade hx
    have y := F.ε_grade (f.grade i x hx)
    change E.ε x ∈ (if i=0 then ⊤ else ⊥ : Submodule k S) at z
    change F.ε (f.map x) ∈ (if i=0 then ⊤ else ⊥ : Submodule k S) at y
    rw [if_neg hi,Submodule.mem_bot] at z y
    exact y.trans z.symm

theorem homotopic (vanish : E.dg.weight 1 = ⊥) :
    ∃ H : E.X →ₗ[k] F.X, E.dg.GrMap (j.pull F.dg) (-1) H ∧
    ∀ x, F.dg.δ (H x) + H (E.dg.δ x) = f.map x - g.map x := by
  let z := (0 : E.X →ₗ[k] S).prod (g.map-f.map)
  have hz : E.dg.GrMap (j.pull F.cone) (-1) z := by
    constructor
    · intro x a
      change ((0:S),g.map (E.dg.action.act a x)-f.map (E.dg.action.act a x)) =
        (U.act (P.π (j.alg a)) 0, F.dg.action.act (j.alg a) (g.map x-f.map x))
      rw [g.right,f.right,map_zero,map_sub]
    · intro i x hx
      have c : i+(-1)+1 = i := by omega
      refine ⟨Submodule.zero_mem _,?_⟩
      change g.map x - f.map x ∈ F.dg.weight (i+(-1)+1)
      rw [c]
      exact Submodule.sub_mem _ (g.grade i x hx) (f.grade i x hx)
  have cl (x) : (j.pull F.cone).δ (z x) = koszulSign k (-1) • z (E.dg.δ x) := by
    rw [sign_neg_one,neg_smul,one_smul]
    apply Prod.ext
    · change F.ε (g.map x-f.map x) = -(0:S)
      have a : F.ε (g.map x) = E.ε x := LinearMap.congr_fun (g.on_augmentation vanish) x
      have b : F.ε (f.map x) = E.ε x := LinearMap.congr_fun (f.on_augmentation vanish) x
      rw [map_sub,a,b,sub_self,neg_zero]
    · change -F.dg.δ (g.map x-f.map x) = -(g.map (E.dg.δ x)-f.map (E.dg.δ x))
      rw [map_sub,g.chain,f.chain]
  obtain ⟨G,hG,eq⟩ := E.projective _ (j.pull F.cone) (j.pull_acyclic F.cone_acyclic)
    (-1) z hz cl
  refine ⟨(LinearMap.snd k S F.X).comp G,⟨?_,?_⟩,?_⟩
  · intro x a; exact congrArg Prod.snd (hG.1 x a)
  · intro i x hx
    have e := ((F.cone_grade _ _).mp (hG.2 i x hx)).2
    rwa [show i+(-1-1)+1=i+(-1) by omega] at e
  · intro x
    have e := eq x
    have sign : koszulSign k (-1-1) = 1 := by
      rw [show (-1:ℤ)-1=0+2*(-1) by omega,sign_even,sign_zero]
    rw [sign,one_smul] at e
    have h : -F.dg.δ (G x).2 - (G (E.dg.δ x)).2 = g.map x - f.map x := congrArg Prod.snd e
    change F.dg.δ (G x).2 + (G (E.dg.δ x)).2 = f.map x - g.map x
    rw [← neg_sub (g.map x) (f.map x),← h]
    abel

#print axioms on_augmentation
#print axioms homotopic
end Comparison
end HigherReconstruction.PeifferBar.NCCR.BCL
end
