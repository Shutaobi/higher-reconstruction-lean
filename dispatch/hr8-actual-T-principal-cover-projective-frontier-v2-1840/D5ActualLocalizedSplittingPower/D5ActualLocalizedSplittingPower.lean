import Mathlib.Algebra.Module.FinitePresentation

/-! A split localized presentation gives an integral map whose
composition is one scalar power of the identity. The source module
for lifting the splitting is the finitely presented module itself,
so local data need not extend as an integral splitting individually. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actual_localized_splitting_scaled
    {R F M F' M' : Type*} [CommRing R]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    [AddCommGroup F'] [Module R F'] [AddCommGroup M'] [Module R M']
    [Module.FinitePresentation R M]
    (S : Submonoid R) (lF : F →ₗ[R] F') (lM : M →ₗ[R] M')
    [IsLocalizedModule S lF] [IsLocalizedModule S lM]
    (q : F →ₗ[R] M) (sLoc : M' →ₗ[R] F')
    (hLoc : (IsLocalizedModule.map S lF lM q).comp sLoc = LinearMap.id) :
    ∃ t : S, ∃ v : M →ₗ[R] F, q.comp v = (t : R) • LinearMap.id := by
  obtain ⟨⟨v, s⟩, hv⟩ := IsLocalizedModule.surj S (IsLocalizedModule.map S lM lF) sLoc
  have hscale : (s : R) • sLoc = IsLocalizedModule.map S lM lF v := hv
  have hmap : IsLocalizedModule.map S lM lM (q.comp v) =
      (s : R) • (LinearMap.id : M' →ₗ[R] M') := by
    rw [IsLocalizedModule.map_comp' S lM lF lM v q, ← hscale, LinearMap.comp_smul, hLoc]
  let w : M →ₗ[R] M := q.comp v - (s : R) • LinearMap.id
  have hz : IsLocalizedModule.map S lM lM w = 0 := by
    change IsLocalizedModule.map S lM lM (q.comp v - (s : R) • LinearMap.id) = 0
    rw [map_sub, hmap, map_smul, IsLocalizedModule.map_id, sub_self]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S (IsLocalizedModule.map S lM lM)).mp hz
  refine ⟨t * s, (t : R) • v, LinearMap.ext fun x => ?_⟩
  have hx := DFunLike.congr_fun ht x
  change (t : R) • (q (v x) - (s : R) • x) = 0 at hx
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, Submonoid.coe_mul,
    LinearMap.id_apply, mul_smul]
  exact sub_eq_zero.mp (by simpa only [smul_sub] using hx)

#print axioms actual_localized_splitting_scaled
end HigherReconstruction.D5ActualAffine
end
