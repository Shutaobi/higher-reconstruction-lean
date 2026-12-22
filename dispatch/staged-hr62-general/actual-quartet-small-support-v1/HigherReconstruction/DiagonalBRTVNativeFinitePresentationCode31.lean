import HigherReconstruction.DiagonalBRTVActualKoszulStrictKernel31

/-! A genuinely coefficient-universe code for finitely generated
modules over the same Noetherian ring. The carrier is the *literal*
quotient of a finite free module by the image of an actual finite
linear relation matrix. This does not yet relabel a complex or
provide a dg comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable (R : Type u) [CommRing R]

structure NativeFinitePresentationCode31 where
  rank : ℕ
  relations : ℕ
  matrix : (Fin relations → R) →ₗ[R] (Fin rank → R)

namespace NativeFinitePresentationCode31
variable {R}

abbrev carrier31 (P : NativeFinitePresentationCode31 R) : Type u :=
  (Fin P.rank → R) ⧸ LinearMap.range P.matrix

instance carrier_finite31 (P : NativeFinitePresentationCode31 R) : Module.Finite R P.carrier31 :=
  Module.Finite.of_surjective (LinearMap.range P.matrix).mkQ (LinearMap.range P.matrix).mkQ_surjective

theorem covers31 [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ P : NativeFinitePresentationCode31 R, Nonempty (P.carrier31 ≃ₗ[R] M) := by
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' R M
  letI : Module.Finite R (LinearMap.ker q) := inferInstance
  obtain ⟨m,j,hj⟩ := Module.Finite.exists_fin' R (LinearMap.ker q)
  let rel : (Fin m → R) →ₗ[R] (Fin n → R) := (LinearMap.ker q).subtype.comp j
  have er : LinearMap.range rel = LinearMap.ker q := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (j z).property
    · intro hy
      obtain ⟨z,hz⟩ := hj ⟨y,hy⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  refine ⟨⟨n,m,rel⟩,?_⟩
  change Nonempty (((Fin n → R) ⧸ LinearMap.range rel) ≃ₗ[R] M)
  rw [er]
  exact ⟨q.quotKerEquivOfSurjective hq⟩

#print axioms carrier_finite31
#print axioms covers31
end NativeFinitePresentationCode31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
