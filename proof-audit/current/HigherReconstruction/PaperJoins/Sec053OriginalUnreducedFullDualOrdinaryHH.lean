import HigherReconstruction.PaperJoins.Sec053UnreducedOrdinaryCechSandwich

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC.FullDualHH
open FiniteQuotient D5Contact.Formal.Geometry ResidueDual
universe u
variable {k R M D : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (P : Parameter k (Stable R M) D)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) P)

/-- The first conjunct is the concrete unreduced bimodule action. The second
is, definitionally, the explicit four conjuncts for all words, the ordinary
differential, genuine boundaries and ordinary cohomology classes. -/
theorem originalUnreducedOrdinaryChange53 :
    UnreducedSandwichValues53 P l ∧
    (letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
     let j : Omega k D ≃ₗ[k] (Loc.H l.t (Stable R M) →ₗ[k] k) :=
       omegaOnUnreducedCech51 AlgEquiv.refl P l
     OrdinaryReadLaws53 (C:=Subring.center D) (A:=Stable R M) (X:=Omega k D)
       (V:=Loc.H l.t (Stable R M) →ₗ[k] k) P.actions j) := by
  refine ⟨originalUnreducedOrdinarySandwich53 P l, ?_⟩
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  exact readOrdinaryLaws53 (C:=Subring.center D) (A:=Stable R M) (X:=Omega k D)
    (V:=Loc.H l.t (Stable R M) →ₗ[k] k) P.actions (omegaOnUnreducedCech51 AlgEquiv.refl P l)

#print axioms originalUnreducedOrdinaryChange53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC.FullDualHH
end
