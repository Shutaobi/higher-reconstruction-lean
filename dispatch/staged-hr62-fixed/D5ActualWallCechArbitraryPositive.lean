import D5ActualWallBoundedCechCycles
import D5ActualWallCechTensorAtFace

/-! For a bounded exact positive Cech complex of flat terms, arbitrary
tensor preserves actual positive exactness, including the two top ends. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R A B M : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

private theorem actualTensor_zeroKer_injective (q : A →ₗ[R] B) (h : q = 0) :
    Function.Injective ((LinearMap.ker q).subtype.rTensor M) := by
  let i := (LinearMap.ker q).subtype
  have hs : Function.Surjective i := by
    intro x
    exact ⟨⟨x, by simp [h]⟩, rfl⟩
  let e : LinearMap.ker q ≃ₗ[R] A := LinearEquiv.ofBijective i ⟨(LinearMap.ker q).injective_subtype, hs⟩
  exact (e.rTensor M).injective

variable (L : ℕ → Type u) [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
  (d : ∀ n, L n →ₗ[R] L (n+1))

theorem actualBoundedCech_positive_arbitraryTensor (N : ℕ) (hTop : d N = 0)
    (hSlots : ∀ n, n ≤ N → Module.Flat R (L n))
    (hExact : ∀ n, n < N → Function.Exact (d n) (d (n+1)))
    (n : ℕ) (hn : n < N) :
    Function.Exact ((d n).rTensor M) ((d (n+1)).rTensor M) := by
  have heN : n+1 ≤ N := by omega
  rcases lt_or_eq_of_le heN with hlt | he
  · have hPure : Function.Injective ((LinearMap.ker (d (n+2))).subtype.rTensor M) := by
      have hn2 : n+2 ≤ N := by omega
      rcases lt_or_eq_of_le hn2 with hlt2 | he2
      · letI : Module.Flat R (LinearMap.ker (d (n+2+1))) :=
          actualBoundedCech_cycles_flat L d N hTop hSlots hExact (n+2+1) (by omega)
        exact actualTensor_injective_of_flatQuotient (LinearMap.ker (d (n+2))).subtype
          (actualCycleToNext (d (n+2)) (d (n+2+1)) (hExact (n+2) hlt2))
          (LinearMap.ker (d (n+2))).injective_subtype
          (actualCycleToNext_exact (d (n+2)) (d (n+2+1)) (hExact (n+2) hlt2))
          (actualCycleToNext_surjective (d (n+2)) (d (n+2+1)) (hExact (n+2) hlt2)) M
      · exact actualTensor_zeroKer_injective (d (n+2)) (by rw [he2, hTop])
    exact actualTensor_exact_of_nextCyclePure (d n) (d (n+1)) (d (n+2))
      (hExact n hn) (hExact (n+1) hlt) hPure
  · have hd0 : d (n+1) = 0 := by rw [he, hTop]
    have hs : Function.Surjective (d n) := by
      intro z
      exact ((hExact n hn) z).mp (by simp only [hd0, LinearMap.zero_apply])
    have ht : Function.Surjective ((d n).rTensor M) := LinearMap.rTensor_surjective M hs
    intro z
    exact ⟨fun _ => ht z, fun _ => by simp only [hd0, LinearMap.rTensor_zero, LinearMap.zero_apply]⟩

#print axioms actualBoundedCech_positive_arbitraryTensor
end HigherReconstruction.D5ActualWallFlatCech
end
