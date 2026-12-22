import HigherReconstruction.OTStep

/-!
# Functoriality of the canonical parameter comparison on H¹ and its dual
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

omit [IsLocalRing (O k)] in
theorem bar_chain : F.bar H (α.trans β) = (F.bar G α).trans (G.bar H β) := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := F.onto x
  rw [AlgEquiv.trans_apply,bar_q,bar_q,bar_q,AlgEquiv.trans_apply]

theorem loc_chain (v : Principal k R) :
    (G.intrinsic H β).loc ((F.intrinsic G α).loc v) = (F.intrinsic H (α.trans β)).loc v := by
  change (Step.chosen G.basis (G.bar H β)).push G.basis
      ((Step.chosen F.basis (F.bar G α)).push F.basis v) =
    (Step.chosen F.basis (F.bar H (α.trans β))).push F.basis v
  rw [Step.push_chain,bar_chain F G H]
  exact Step.independent F.basis _ H.basis (Step.chosen H.basis _) _ v

theorem dual_chain (u : Omega k R) :
    (G.intrinsic H β).dual ((F.intrinsic G α).dual u) =
    (F.intrinsic H (α.trans β)).dual u := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (F.intrinsic H (α.trans β)).loc.surjective v
  rw [LocalMap.dual_apply,←loc_chain F G H,LocalMap.dual_apply,LocalMap.dual_apply]

#print axioms bar_chain
#print axioms loc_chain
#print axioms dual_chain
end HigherReconstruction.ResidueDual.Parameter
