import HigherReconstruction.OTLocal

/-!
# Composition on normalized Hochschild cohomology with intrinsic coefficients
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

def carry : F.actions.HH3 ≃ G.actions.HH3 := (F.intrinsic G α).change.transportEquiv

theorem carry_chain (u : F.actions.HH3) :
    G.carry H β (F.carry G α u) = F.carry H (α.trans β) u := by
  induction u using Submodule.Quotient.induction_on with
  | _ g =>
    change (G.intrinsic H β).change.transport
        ((F.intrinsic G α).change.transport (F.actions.kappa g)) =
      (F.intrinsic H (α.trans β)).change.transport (F.actions.kappa g)
    rw [FixedPhi.Change.transport_kappa,FixedPhi.Change.transport_kappa,
        FixedPhi.Change.transport_kappa]
    apply congrArg H.actions.kappa
    apply Subtype.ext
    funext x y z
    exact dual_chain F G H α β
      (g.val (α.symm (β.symm x)) (α.symm (β.symm y)) (α.symm (β.symm z)))

def pushed (s : Set F.actions.HH3) : Set G.actions.HH3 :=
  F.carry G α '' s

theorem pushed_chain (s : Set F.actions.HH3) :
    G.pushed H β (F.pushed G α s) = F.pushed H (α.trans β) s := by
  unfold pushed
  rw [Set.image_image]
  exact congrArg (fun f => f '' s) (funext (carry_chain F G H α β))

variable {E : Type u} [Ring E] [Algebra k E] (K : Parameter k E T)
  (a : A ≃ₐ[k] E) (b : B ≃ₐ[k] E) (σ : E ≃ₐ[k] E)

theorem orbit (s : Set F.actions.HH3) (t : Set G.actions.HH3)
    (h : F.pushed G ((a.trans σ).trans b.symm) s = t) :
    K.pushed K σ (F.pushed K a s) = G.pushed K b t := by
  have e : (((a.trans σ).trans b.symm).trans b) = a.trans σ := by
    apply AlgEquiv.ext
    intro x
    rw [AlgEquiv.trans_apply,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
  rw [pushed_chain,←h,pushed_chain,e]

#print axioms carry_chain
#print axioms pushed_chain
#print axioms orbit
end HigherReconstruction.ResidueDual.Parameter
