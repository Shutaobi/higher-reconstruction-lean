import HigherReconstruction.GMPlain

/-!
# All positive degrees of Hom(P•,R), using successive kernels
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]



set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000

abbrev syz (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :=
  LinearMap.ker (proj R M)

/-- Cohomology in degree n+1 of Hom(P•,R), for the finite free
resolution whose (i+1)-st free term covers the kernel at degree i. -/
def cochain (R : Type u) [CommRing R] [IsNoetherianRing R] :
    ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → [Module.Finite R M] → Type u
  | 0, M, _, _, _ => cohom (presentation R M) (presentation R (syz R M))
      (presentation R (syz R (syz R M)))
  | n+1, M, _, _, _ => cochain R n (syz R M)

variable (R) [IsNoetherianRing R]

theorem recognized (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Nonempty (positive R n M ≃ cochain R n M) := by
  induction n generalizing M with
  | zero =>
    rw [positive,cochain]
    exact ⟨compute (presentation R M) (presentation R (syz R M)) (presentation R (syz R (syz R M)))⟩
  | succ n ih =>
    rw [positive,cochain]
    exact ih (syz R M)

theorem positive_vanish (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Subsingleton (cochain R n M)) : Subsingleton (positive R n M) := by
  obtain ⟨e⟩ := recognized R n M
  exact e.subsingleton_congr.mpr h

#print axioms cochain
#print axioms recognized
#print axioms positive_vanish

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace

