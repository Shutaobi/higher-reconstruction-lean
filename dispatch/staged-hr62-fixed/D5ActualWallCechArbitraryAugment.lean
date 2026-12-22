import D5ActualWallBoundedCechCycles
import D5ActualWallCechTensorAtFace

/-! The literal augmented Cech row controls ordinary end after arbitrary
scalar extension, for the actual finite signed complex once identified. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R U M : Type u} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
  (L : ℕ → Type u) [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
  (d : ∀ n, L n →ₗ[R] L (n+1)) (aug : U →ₗ[R] L 0)

theorem actualBoundedCech_augmentation_arbitraryTensor (N : ℕ) (hN : 1 < N)
    (hTop : d N = 0) (hSlots : ∀ n, n ≤ N → Module.Flat R (L n))
    (hExact : ∀ n, n < N → Function.Exact (d n) (d (n+1)))
    (ha : Function.Injective aug) (hex : Function.Exact aug (d 0)) :
    Module.Flat R U ∧ Function.Injective (aug.rTensor M) ∧
      Function.Exact (aug.rTensor M) ((d 0).rTensor M) := by
  have h0 : 0 < N := by omega
  have hFlat := actualBoundedCech_cycles_flat L d N hTop hSlots hExact
  letI : Module.Flat R (L 0) := hSlots 0 (Nat.zero_le N)
  letI : Module.Flat R (LinearMap.ker (d 1)) := hFlat 1 hN.le
  letI : Module.Flat R (LinearMap.ker (d 2)) := hFlat 2 (by omega)
  let p := actualCycleToNext (d 0) (d 1) (hExact 0 h0)
  have hp : Function.Surjective p := actualCycleToNext_surjective (d 0) (d 1) (hExact 0 h0)
  have hpExact : Function.Exact aug p := by
    intro x
    have h : p x = 0 ↔ d 0 x = 0 :=
      ⟨fun y => congrArg Subtype.val y, fun y => Subtype.ext y⟩
    exact h.trans (hex x)
  have hPure : Function.Injective ((LinearMap.ker (d 1)).subtype.rTensor M) :=
    actualTensor_injective_of_flatQuotient (LinearMap.ker (d 1)).subtype
      (actualCycleToNext (d 1) (d 2) (hExact 1 hN))
      (LinearMap.ker (d 1)).injective_subtype (actualCycleToNext_exact (d 1) (d 2) (hExact 1 hN))
      (actualCycleToNext_surjective (d 1) (d 2) (hExact 1 hN)) M
  exact ⟨actualFlat_of_flat_shortExact aug p ha hpExact hp,
    actualTensor_injective_of_flatQuotient aug p ha hpExact hp M,
    actualTensor_exact_of_nextCyclePure aug (d 0) (d 1) hex (hExact 0 h0) hPure⟩

#print axioms actualBoundedCech_augmentation_arbitraryTensor
end HigherReconstruction.D5ActualWallFlatCech
end
