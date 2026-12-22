import HigherReconstruction.DiagonalBRTVLiteralBlockCokerMaps31

/-! Transport the ordinary arbitrary-target linear extension
property through an explicitly supplied linear equivalence of
the two pushout carriers. No cone or ring-map reduction occurs. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
universe u
variable {R B C D E W : Type u} [CommRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
  [AddCommGroup W] [Module R W]

def linearPairExtensions31 (i : B →ₗ[R] D) (j : C →ₗ[R] D)
    (u : B →ₗ[R] W) (v : C →ₗ[R] W) (w : D →ₗ[R] W) : Prop :=
  (∀ b, w (i b) = u b) ∧ (∀ c, w (j c) = v c)

theorem linearPairExtensions_pullback31 (e : D ≃ₗ[R] E)
    (i : B →ₗ[R] D) (j : C →ₗ[R] D) (u : B →ₗ[R] W) (v : C →ₗ[R] W)
    (H : ∃! w, linearPairExtensions31 (e.toLinearMap.comp i) (e.toLinearMap.comp j) u v w) :
    ∃! w, linearPairExtensions31 i j u v w := by
  obtain ⟨w,hw,hu⟩ := H
  let z := w.comp e.toLinearMap
  have hz : linearPairExtensions31 i j u v z := ⟨hw.1,hw.2⟩
  refine ⟨z,hz,?_⟩
  intro t ht
  let s := t.comp e.symm.toLinearMap
  have hs : linearPairExtensions31 (e.toLinearMap.comp i) (e.toLinearMap.comp j) u v s := by
    refine ⟨?_,?_⟩
    · intro b
      exact (congrArg t (e.symm_apply_apply (i b))).trans (ht.1 b)
    · intro c
      exact (congrArg t (e.symm_apply_apply (j c))).trans (ht.2 c)
  have h := hu s hs
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun g : E →ₗ[R] W => g (e x)) h
  exact (congrArg t (e.symm_apply_apply x)).symm.trans hx

#print axioms linearPairExtensions31
#print axioms linearPairExtensions_pullback31
end HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
end
