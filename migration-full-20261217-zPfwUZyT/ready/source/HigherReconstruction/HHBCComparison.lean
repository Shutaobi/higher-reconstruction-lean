import HigherReconstruction.HHBCFaithful
/-!
## Comparing resolutions across restriction

We solve a lifting problem into the *pulled back* acyclic cone.
In particular we do not regard the restricted Q-resolution as projective.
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

variable (j : Arrow D P) {q : R →ₐ[k] A} {U : RightAct k A S}
  (E : Resolution D (inflate q U)) (F : Resolution P U)

structure Comparison where
  map : E.X →ₗ[k] F.X
  right : ∀ x a, map (E.dg.action.act a x) = F.dg.action.act (j.alg a) (map x)
  grade : ∀ i x, x ∈ E.dg.weight i → map x ∈ F.dg.weight i
  chain : ∀ x, F.dg.δ (map x) = map (E.dg.δ x)
  over : ∀ x, E.dg.δ x = 0 → F.ε (map x) = E.ε x

theorem compare_exists (h : j.Over q) : Nonempty (Comparison j E F) := by
  let z := E.ε.prod (0 : E.X →ₗ[k] F.X)
  have hz : E.dg.GrMap (j.pull F.cone) 0 z := by
    constructor
    · intro x a
      change (E.ε (E.dg.action.act a x), (0:F.X)) =
        (U.act (P.π (j.alg a)) (E.ε x),F.dg.action.act (j.alg a) 0)
      rw [E.ε_act,h a,map_zero]
      rfl
    · intro i x hx
      rw [add_zero]
      exact ⟨E.ε_grade hx,Submodule.zero_mem _⟩
  have cl (x) : (j.pull F.cone).δ (z x) = koszulSign k 0 • z (E.dg.δ x) := by
    rw [sign_zero,one_smul]
    change (F.ε 0, -F.dg.δ 0) = (E.ε (E.dg.δ x), (0:F.X))
    rw [map_zero,map_zero,neg_zero,E.chain]
  obtain ⟨G,hG,eq⟩ := E.projective _ (j.pull F.cone)
    (j.pull_acyclic F.cone_acyclic) 0 z hz cl
  have he (x : E.X) :
      (F.ε (G x).2 + (G (E.dg.δ x)).1, -F.dg.δ (G x).2 + (G (E.dg.δ x)).2) =
          (E.ε x,(0:F.X)) := by
    have e := eq x
    rw [show (0:ℤ)-1 = -1 by omega,sign_neg_one,neg_smul,one_smul,sub_neg_eq_add] at e
    exact e
  refine ⟨⟨(LinearMap.snd k S F.X).comp G,?_,?_,?_,?_⟩⟩
  · intro x a; exact congrArg Prod.snd (hG.1 x a)
  · intro i x hx
    have hp := ((F.cone_grade _ _).mp (hG.2 i x hx)).2
    rwa [show i+(0-1)+1=i by omega] at hp
  · intro x
    exact neg_add_eq_zero.mp (Prod.mk.inj (he x)).2
  · intro x hx
    have hp := (Prod.mk.inj (he x)).1
    rw [hx,map_zero,Prod.fst_zero,add_zero] at hp
    exact hp

def comparison (h : j.Over q) : Comparison j E F :=
  Classical.choice (compare_exists j E F h)

#print axioms compare_exists
end HigherReconstruction.PeifferBar.NCCR.BCL
end
