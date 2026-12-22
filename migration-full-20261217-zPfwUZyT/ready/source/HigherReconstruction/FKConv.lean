import HigherReconstruction.FKIndex

/-!
# Splitting Cauchy convolution across a distinguished variable
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open IsLocalRing MvPowerSeries
open scoped Classical
universe u v w
variable {k : Type u} [CommRing k] {I : Type v} {J : Type w}



open Finset (antidiagonal mem_antidiagonal)

variable (e : (J →₀ ℕ) ≃+ ℕ × (I →₀ ℕ))

theorem convolution (f : (ℕ × (I →₀ ℕ)) → (ℕ × (I →₀ ℕ)) → k) (n : J →₀ ℕ) :
    (∑ p ∈ antidiagonal n, f (e p.1) (e p.2)) =
      ∑ q ∈ antidiagonal (e n).1, ∑ r ∈ antidiagonal (e n).2,
        f (q.1,r.1) (q.2,r.2) := by
  let g := fun z : (ℕ × ℕ) × ((I →₀ ℕ) × (I →₀ ℕ)) =>
    f (z.1.1,z.2.1) (z.1.2,z.2.2)
  rw [←Finset.sum_product _ _ g]
  refine Finset.sum_bij'
    (fun p _ => (((e p.1).1,(e p.2).1),((e p.1).2,(e p.2).2)))
    (fun z _ => (e.symm (z.1.1,z.2.1),e.symm (z.1.2,z.2.2))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have he : e p.1 + e p.2 = e n := by rw [←map_add,mem_antidiagonal.mp hp]
    exact Finset.mem_product.mpr
      ⟨mem_antidiagonal.mpr (congrArg Prod.fst he),mem_antidiagonal.mpr (congrArg Prod.snd he)⟩
  · intro z hz
    obtain ⟨hq,hr⟩ := Finset.mem_product.mp hz
    apply mem_antidiagonal.mpr
    apply e.injective
    rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
    exact Prod.ext (mem_antidiagonal.mp hq) (mem_antidiagonal.mp hr)
  · intro p _
    exact Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  · rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ _
    simp
  · exact fun _ _ => rfl

#print axioms convolution
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series

