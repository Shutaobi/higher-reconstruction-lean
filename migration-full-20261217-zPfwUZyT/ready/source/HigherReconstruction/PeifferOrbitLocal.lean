import HigherReconstruction.PeifferOrbitSteps
/-! # Intrinsic local cohomology pushforward and dual under composition -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
universe u
variable {k R S T : Type u} [Field k] [Ring R] [Ring S] [Ring T]
    [Algebra (O k) R] [Algebra (O k) S] [Algebra (O k) T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [IsScalarTower k (O k) T]
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 125000

variable {A B C : Type u} [Ring A] [Ring B] [Ring C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    (F : Parameter k A R) (G : Parameter k B S) (H : Parameter k C T)
    (φ : A ≃ₐ[k] B) (ψ : B ≃ₐ[k] C)


theorem bar_trans :
    F.bar H (φ.trans ψ) = (F.bar G φ).trans (G.bar H ψ) := by
  ext y
  obtain ⟨x,rfl⟩ := F.onto y
  rw [AlgEquiv.trans_apply,F.bar_q,F.bar_q,G.bar_q]
  rfl

theorem bar_id :
    F.bar F AlgEquiv.refl = AlgEquiv.refl := by
  ext y
  obtain ⟨x,rfl⟩ := F.onto y
  rw [bar_q]
  rfl

variable [IsLocalRing (O k)]

theorem intrinsic_step {θ : R ≃ₐ[k] S} (h : F.bar G φ = θ) (t : Step θ)
    (x : Principal k R) : (F.intrinsic G φ).loc x = t.push F.basis x := by
  subst θ
  exact Step.independent F.basis (Step.chosen F.basis (F.bar G φ)) G.basis
    (Step.chosen G.basis (F.bar G φ).symm) t x

theorem intrinsic_trans (x : Principal k R) :
    (F.intrinsic H (φ.trans ψ)).loc x =
      (G.intrinsic H ψ).loc ((F.intrinsic G φ).loc x) := by
  let p := Step.chosen F.basis (F.bar G φ)
  let q := Step.chosen G.basis (G.bar H ψ)
  exact (F.intrinsic_step H _ (F.bar_trans G H φ ψ) (p.compose q) x).trans
    (Step.compose_push F.basis G.basis p q x)

theorem intrinsic_id (x : Principal k R) :
    (F.intrinsic F AlgEquiv.refl).loc x = x :=
  (F.intrinsic_step F _ F.bar_id (Step.unchanged k R) x).trans
    (Step.unchanged_push F.basis x)

theorem intrinsic_dual_trans (x : Omega k R) :
    (F.intrinsic H (φ.trans ψ)).dual x =
      (G.intrinsic H ψ).dual ((F.intrinsic G φ).dual x) := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (F.intrinsic H (φ.trans ψ)).loc.surjective z
  rw [LocalMap.dual_apply,intrinsic_trans F G H φ ψ,
    LocalMap.dual_apply,LocalMap.dual_apply]

theorem intrinsic_dual_id (x : Omega k R) :
    (F.intrinsic F AlgEquiv.refl).dual x = x := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  have hz := (F.intrinsic F AlgEquiv.refl).dual_apply x z
  rwa [intrinsic_id] at hz

#print axioms intrinsic_trans
#print axioms intrinsic_dual_trans
#print axioms intrinsic_dual_id

end HigherReconstruction.ResidueDual.Parameter

