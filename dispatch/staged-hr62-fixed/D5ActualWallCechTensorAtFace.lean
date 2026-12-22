import D5ActualWallCechCycleStep

/-! Tensor exactness at one original cochain slot reduces to purity
of the actual subsequent cycle inclusion. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R A B C D M : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D] [AddCommGroup M] [Module R M]
  (a : A →ₗ[R] B) (b : B →ₗ[R] C) (c : C →ₗ[R] D)
  (hab : Function.Exact a b) (hbc : Function.Exact b c)

theorem actualTensor_exact_of_nextCyclePure
    (hPure : Function.Injective ((LinearMap.ker c).subtype.rTensor M)) :
    Function.Exact (a.rTensor M) (b.rTensor M) := by
  let q := actualCycleToNext a b hab
  let p := actualCycleToNext b c hbc
  let i := (LinearMap.ker b).subtype
  let j := (LinearMap.ker c).subtype
  have haT : a.rTensor M = (i.rTensor M).comp (q.rTensor M) := by
    rw [← LinearMap.rTensor_comp]
    exact congrArg (fun f : A →ₗ[R] B => f.rTensor M) (actualCycleToNext_factor a b hab).symm
  have hbT : b.rTensor M = (j.rTensor M).comp (p.rTensor M) := by
    rw [← LinearMap.rTensor_comp]
    exact congrArg (fun f : B →ₗ[R] C => f.rTensor M) (actualCycleToNext_factor b c hbc).symm
  have hrow : Function.Exact (i.rTensor M) (p.rTensor M) :=
    _root_.rTensor_exact M (actualCycleToNext_exact b c hbc) (actualCycleToNext_surjective b c hbc)
  have he : Function.Exact (i.rTensor M) (b.rTensor M) := by
    rw [hbT]
    exact hrow.comp_injective (j.rTensor M) hPure (map_zero _)
  rw [haT]
  intro x
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := (he x).mp hx
    obtain ⟨v, hv⟩ := LinearMap.rTensor_surjective M (actualCycleToNext_surjective a b hab) u
    exact ⟨v, (congrArg (i.rTensor M) hv).trans hu⟩
  · rintro ⟨v, rfl⟩
    exact (he _).mpr ⟨q.rTensor M v, rfl⟩

#print axioms actualTensor_exact_of_nextCyclePure
end HigherReconstruction.D5ActualWallFlatCech
end
