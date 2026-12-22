import HigherReconstruction.FEMove
import HigherReconstruction.FEBound

/-!
# Freeness on the regular locus from the MCM hypothesis on a hypersurface
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}


open Depth

variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] [IsLocalRing R]
  [Module.Finite R M] {d : ℕ} (h : Hyp S R) (p : Parameters S (d+1))
  (mcm : AtLeast R M d)

include h p mcm in
theorem mcm_presentation :
    ∃ m n : ℕ, Nonempty (Slice S (Fin m → S) (Fin n → S) M) := by
  letI := Depth.finite (M:=M) h
  obtain ⟨l,hl,hm,r⟩ := lift_depth h mcm
  exact one_step (ab p l hm r (by rw [hl,Nat.add_comm]))

include h p mcm in
theorem free_mcm [IsDomain R] [IsNoetherianRing R] : FreeOnRegular R M := by
  obtain ⟨_,_,⟨e⟩⟩ := mcm_presentation h p mcm
  exact ambient_free h e

#print axioms mcm_presentation
#print axioms free_mcm
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

