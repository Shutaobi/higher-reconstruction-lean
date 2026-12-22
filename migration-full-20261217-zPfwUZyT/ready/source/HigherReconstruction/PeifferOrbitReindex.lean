import HigherReconstruction.PeifferOrbitMarked
/-!
# Any common algebra can carry a transported parameter chart
The quotient and the actual cofinal denominator map for this first
marking are identities. Other choices use phiStar_rename.
-/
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


def reindex (α : A ≃ₐ[k] C) : Parameter k C R where
  q := F.q.comp α.symm.toAlgHom
  onto := F.onto.comp α.symm.surjective
  small := by
    let W := LinearMap.ker (F.q.comp α.symm.toAlgHom).toLinearMap
    let h : W →ₗ[k] LinearMap.ker F.q.toLinearMap :=
      (α.symm.toLinearMap.comp W.subtype).codRestrict _ fun x => x.property
    letI := F.small
    exact Module.Finite.of_injective h fun x y e =>
      Subtype.ext (α.symm.injective (congrArg Subtype.val e))
  g := α.toAlgHom.toRingHom.comp F.g
  scalar o := by
    change F.q (α.symm (α (F.g o))) = _
    rw [α.symm_apply_apply,F.scalar]
  I := F.I
  basis := F.basis

theorem reindex_bar (α : A ≃ₐ[k] C) :
    F.bar (F.reindex α) α = AlgEquiv.refl := by
  ext y
  obtain ⟨x,rfl⟩ := F.onto y
  rw [bar_q]
  exact congrArg F.q (α.symm_apply_apply x)

variable [IsLocalRing (O k)]

theorem reindex_loc (α : A ≃ₐ[k] C) (v : Principal k R) :
    (F.intrinsic (F.reindex α) α).loc v = v :=
  (F.intrinsic_step (F.reindex α) α (F.reindex_bar α) (Step.unchanged k R) v).trans
    (Step.unchanged_push F.basis v)

#print axioms reindex
#print axioms reindex_loc

end HigherReconstruction.ResidueDual.Parameter

