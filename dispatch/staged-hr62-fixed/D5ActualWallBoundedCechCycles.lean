import D5ActualWallCechCycleStep

/-! Descending flatness of the literal cycles of a bounded exact
nonnegative cochain diagram, including the degree zero cycles. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R : Type u} [CommRing R] (L : ℕ → Type u)
  [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
  (d : ∀ n, L n →ₗ[R] L (n+1))

theorem actualBoundedCech_cycles_flat (N : ℕ) (hTop : d N = 0)
    (hSlots : ∀ n, n ≤ N → Module.Flat R (L n))
    (hExact : ∀ n, n < N → Function.Exact (d n) (d (n+1))) :
    ∀ n, n ≤ N → Module.Flat R (LinearMap.ker (d n)) := by
  have htop : Module.Flat R (LinearMap.ker (d N)) := by
    letI : Module.Flat R (L N) := hSlots N le_rfl
    let i := (LinearMap.ker (d N)).subtype
    have hi : Function.Injective i := (LinearMap.ker (d N)).injective_subtype
    have hs : Function.Surjective i := by
      intro x
      exact ⟨⟨x, by simp [hTop]⟩, rfl⟩
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective i ⟨hi, hs⟩)
  have aux : ∀ k, k ≤ N → Module.Flat R (LinearMap.ker (d (N-k))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using htop
    | succ k ih =>
      intro hk
      have hn : N - (k+1) < N := by omega
      have hs : N - (k+1) + 1 = N-k := by omega
      letI : Module.Flat R (L (N-(k+1))) := hSlots _ hn.le
      letI : Module.Flat R (LinearMap.ker (d (N-(k+1)+1))) := by
        rw [hs]
        exact ih (Nat.le_of_succ_le hk)
      exact actualCycleFlat_step (d (N-(k+1))) (d (N-(k+1)+1)) (hExact _ hn)
  intro n hn
  have h : N - (N-n) = n := by omega
  simpa only [h] using aux (N-n) (Nat.sub_le _ _)

#print axioms actualBoundedCech_cycles_flat
end HigherReconstruction.D5ActualWallFlatCech
end
