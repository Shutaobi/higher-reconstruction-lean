import HigherReconstruction.DiagonalBRTVLiteralBlockCokerMaps31

/-! Read the same cokernel across two exactly conjugate displayed
linear maps. Both quotient maps are the actual basis coordinate
maps, not coker existence picked independently. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
universe u v
variable {R : Type u} [CommRing R] {A B C D : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  (f : A →ₗ[R] B) (g : C →ₗ[R] D) (u : A ≃ₗ[R] C) (v : B ≃ₗ[R] D)
  (h : ∀ a, v (f a)=g (u a))

def cokerConjugateForward31 : (B ⧸ LinearMap.range f) →ₗ[R] (D ⧸ LinearMap.range g) :=
  (LinearMap.range f).mapQ (LinearMap.range g) v.toLinearMap (by
    rintro b ⟨a,rfl⟩
    exact ⟨u a,(h a).symm⟩)

include u v h in
def cokerConjugateBack31 : (D ⧸ LinearMap.range g) →ₗ[R] (B ⧸ LinearMap.range f) :=
  (LinearMap.range g).mapQ (LinearMap.range f) v.symm.toLinearMap (by
    rintro b ⟨c,rfl⟩
    refine ⟨u.symm c,?_⟩
    apply v.injective
    calc
      v (f (u.symm c)) = g (u (u.symm c)) := h _
      _ = g c := congrArg g (u.apply_symm_apply c)
      _ = v (v.symm (g c)) := (v.apply_symm_apply (g c)).symm)

def cokerConjugateEquiv31 : (B ⧸ LinearMap.range f) ≃ₗ[R] (D ⧸ LinearMap.range g) :=
  LinearEquiv.ofLinear (cokerConjugateForward31 f g u v h) (cokerConjugateBack31 f g u v h)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨d,rfl⟩ := (LinearMap.range g).mkQ_surjective x
      change (LinearMap.range g).mkQ (v (v.symm d)) = (LinearMap.range g).mkQ d
      rw [v.apply_symm_apply])
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨b,rfl⟩ := (LinearMap.range f).mkQ_surjective x
      change (LinearMap.range f).mkQ (v.symm (v b)) = (LinearMap.range f).mkQ b
      rw [v.symm_apply_apply])

theorem cokerConjugateEquiv_mk31 (b : B) :
    cokerConjugateEquiv31 f g u v h ((LinearMap.range f).mkQ b) =
      (LinearMap.range g).mkQ (v b) := rfl

#print axioms cokerConjugateEquiv31
#print axioms cokerConjugateEquiv_mk31
end HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
end
