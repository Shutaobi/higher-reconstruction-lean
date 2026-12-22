import HigherReconstruction.OTCoh

/-!
# Canonical transport acts by the identity and respects inverse changes
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
open scoped Classical
universe u
variable {k R S T : Type u} [Field k] [Ring R] [Ring S] [Ring T]
  [Algebra (O k) R] [Algebra (O k) S] [Algebra (O k) T]
  [Algebra k R] [Algebra k S] [Algebra k T]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [IsScalarTower k (O k) T]

variable {A B C : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
  (F : Parameter k A R) (G : Parameter k B S) (H : Parameter k C T)
  (α : A ≃ₐ[k] B) (β : B ≃ₐ[k] C) [IsLocalRing (O k)]

theorem carry_refl (x : F.actions.HH3) :
    F.carry F (AlgEquiv.refl) x = x := by
  apply (F.carry F (AlgEquiv.refl)).injective
  rw [carry_chain]
  rfl

theorem pushed_refl (s : Set F.actions.HH3) :
    F.pushed F (AlgEquiv.refl) s = s := by
  unfold pushed
  rw [show ⇑(F.carry F (AlgEquiv.refl)) = id from funext (carry_refl F),Set.image_id]

theorem pushed_inverse (s : Set F.actions.HH3) :
    G.pushed F α.symm (F.pushed G α s) = s := by
  rw [pushed_chain,show α.trans α.symm = AlgEquiv.refl from
    AlgEquiv.ext (fun x => α.symm_apply_apply x),pushed_refl]

theorem orbit_iff {E : Type u} [Ring E] [Algebra k E] (K : Parameter k E T)
    (a : A ≃ₐ[k] E) (b : B ≃ₐ[k] E) (σ : E ≃ₐ[k] E)
    (s : Set F.actions.HH3) (t : Set G.actions.HH3) :
    F.pushed G ((a.trans σ).trans b.symm) s = t ↔
    K.pushed K σ (F.pushed K a s) = G.pushed K b t := by
  refine ⟨orbit F G K a b σ s t,fun h => ?_⟩
  have e := congrArg (K.pushed G b.symm) h
  rwa [pushed_inverse,pushed_chain,pushed_chain] at e

#print axioms carry_refl
#print axioms orbit_iff
end HigherReconstruction.ResidueDual.Parameter
