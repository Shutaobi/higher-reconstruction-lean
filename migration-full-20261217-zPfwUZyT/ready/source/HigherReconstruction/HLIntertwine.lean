import HigherReconstruction.HLProject
import HigherReconstruction.HLConjugate

/-!
# Simultaneous transport of the labelled projectors on the sum cover
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1400000


variable {ι : Type} [Finite ι] {A B C : ι → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

variable (e : M ≃ₗ[R] (∀ i, A i)) (σ : Equiv.Perm ι)
  (w : ∀ i, StablePair R (A (σ i)) (B i))

def reorder : StablePair R M (∀ i, B i) :=
  (ofEquiv (e.trans (LinearEquiv.piCongrLeft R A σ).symm)).trans (sum w)

theorem reorder_at (x : M) (j : ι) :
    (reorder e σ w).a x j = (w j).a (e x (σ j)) := rfl

variable [DecidableEq ι]

theorem reindexed (p : ∀ i, Slice R (B i) (C i) (A i)) (z : ι → Module.End R M)
    (hz : ∀ i, Projection e (z i) i) (i : ι) :
    Intertwines (sumCover e p) (reorder e σ w) (z i) (z (σ i)) := by
  refine ⟨_,sum_induces p (hz i),?_⟩
  intro x
  funext j
  rw [pick_at,reorder_at,reorder_at,hz]
  by_cases h : j = i
  · rw [if_pos h,if_pos (congrArg σ h)]
  · rw [if_neg h,if_neg (fun hj => h (σ.injective hj)),map_zero]

#print axioms reorder_at
#print axioms reindexed

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair

