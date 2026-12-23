import HigherReconstruction.ILFrame

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing

universe u
variable {S R M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M] [IsScalarTower S R M]

omit [IsDomain R] in
/-- A finite free presentation and a matrix factorization for M itself, without
an NCCR order. If M is zero the presentation used here has both ranks zero. -/
theorem originalModifyingMCMFrame51
    (h : Hyp S R) (p : Depth.Parameters S 4)
    (depth : Depth.AtLeast R (Module.End R (R × M)) 3) :
    ∃ m n : ℕ, ∃ F : Fibre.MF S h.w m n, Nonempty (Fibre.Frame (h:=h) F M) := by
  have presented : ∃ m n : ℕ, Nonempty (Slice S (Fin m → S) (Fin n → S) M) := by
    rcases subsingleton_or_nontrivial M with hM | hM
    · letI : Subsingleton M := hM
      letI : Subsingleton (Fin 0 → S) := ⟨fun x y => funext fun i => Fin.elim0 i⟩
      refine ⟨0,0,⟨⟨0,0,?_,?_,?_⟩⟩⟩
      · exact fun _ _ _ => Subsingleton.elim _ _
      · exact fun x => ⟨0,Subsingleton.elim _ x⟩
      · exact fun x => ⟨fun _ => ⟨0,Subsingleton.elim _ x⟩,fun _ => Subsingleton.elim _ _⟩
    · letI : Nontrivial M := hM
      have cm : Depth.AtLeast R M 3 :=
        Depth.along_split (LinearMap.inr R R M) (LinearMap.snd R R M) rfl (Depth.generator depth)
      exact mcm_presentation h p cm
  obtain ⟨m,n,⟨e⟩⟩ := presented
  obtain ⟨d,first⟩ := h.pair e
  exact ⟨m,n,⟨d.B,d.A,d.BA,d.AB⟩,⟨⟨e,first⟩⟩⟩

#print axioms originalModifyingMCMFrame51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
