import HigherReconstruction.PaperJoins.Sec051OriginalModifyingMCMFrameWithZero

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing

universe u
variable {S R M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M] [IsScalarTower S R M]

/-- A single matrix factorization and its frame for the original module.
No choice of rank is prescribed, including when M is zero. -/
def originalChosenMCMFrame51 (h : Hyp S R) (p : Depth.Parameters S 4)
    (depth : Depth.AtLeast R (Module.End R (R × M)) 3) :
    Σ m : ℕ, Σ n : ℕ, Σ F : Fibre.MF S h.w m n, Fibre.Frame (h:=h) F M :=
  Classical.choice (show Nonempty
    (Σ m : ℕ, Σ n : ℕ, Σ F : Fibre.MF S h.w m n, Fibre.Frame (h:=h) F M) from by
      obtain ⟨m,n,F,⟨U⟩⟩ := originalModifyingMCMFrame51 (M:=M) h p depth
      exact ⟨⟨m,n,F,U⟩⟩)

#print axioms originalChosenMCMFrame51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
