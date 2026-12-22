import HigherReconstruction.FBTotal

/-!
# Global MCM presentation over S gives a complete resolution and local freeness over R
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}


variable (h : Hyp S R) (e : Slice S (Fin m → S) (Fin n → S) M)

include h e in
theorem ambient_total : Nonempty (Total R M) := by
  obtain ⟨d,first⟩ := h.pair e
  obtain ⟨r⟩ := reduced_of first
  exact ⟨r.total⟩

include h e in
theorem ambient_free [IsDomain R] [IsNoetherianRing R] [Module.Finite R M] :
    FreeOnRegular R M := by
  obtain ⟨t⟩ := ambient_total h e
  exact free_regular t

#print axioms ambient_total
#print axioms ambient_free
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

