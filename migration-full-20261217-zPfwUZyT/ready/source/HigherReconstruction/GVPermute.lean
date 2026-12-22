import HigherReconstruction.GVSum
import HigherReconstruction.GVShift

/-!
# Stable syzygy of a finite sum is fixed when the summands are permuted
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1500000

variable {ι : Type} [Finite ι] {A B C : ι → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
namespace StablePair



/-- The kernel of the finite direct sum of the chosen presentations
is the finite direct sum of their actual kernels. -/
def sumCover (e : M ≃ₗ[R] (∀ i, A i)) (p : ∀ i, Slice R (B i) (C i) (A i)) :
    Slice R (∀ i, B i) (∀ i, C i) M where
  i := diagonal fun i => (p i).i
  p := e.symm.toLinearMap.comp (diagonal fun i => (p i).p)
  inj := fun x y h => funext fun i => (p i).inj (congrFun h i)
  onto := by
    intro x
    choose y hy using fun i => (p i).onto (e x i)
    exact ⟨y,e.symm_apply_eq.mpr (funext hy)⟩
  exactness := by
    intro x
    change e.symm (diagonal _ x) = 0 ↔ _
    rw [map_eq_zero_iff e.symm e.symm.injective]
    constructor
    · intro h
      choose y hy using fun i => ((p i).exactness (x i)).mp (congrFun h i)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i => (p i).zero (y i)

/-- No representation of a shift in the factorization category occurs
on the input side. Each summand uses its own finite-free cover. -/
theorem permuted [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)]
    (e : M ≃ₗ[R] (∀ i, A i)) (σ : Equiv.Perm ι)
    (p : ∀ i, Slice R (B i) (C i) (A i))
    (w : ∀ i, StablePair R (A (σ i)) (B i)) : SyzygyFixed R M := by
  let b := e.trans (LinearEquiv.piCongrLeft R A σ).symm
  exact ⟨(∀ i, B i),(∀ i, C i),inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨sumCover e p⟩,⟨(ofEquiv b).trans (sum w)⟩⟩

#print axioms sumCover
#print axioms permuted

end StablePair
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

