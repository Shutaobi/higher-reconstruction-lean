import HigherReconstruction.NBLocus
import HigherReconstruction.MHSingle
import HigherReconstruction.PeifferStable

/-!
# Isolatedness is invariant under an abstract stable algebra isomorphism
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical

open PCDual.GZ.Jacobi
variable {k A B : Type} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

theorem listed_change (φ : A ≃ₐ[k] B) (h : Single.Listed k A) : Single.Listed k B := by
  unfold Single.Listed at *
  rcases h with ⟨m,hm,⟨p⟩⟩|q|r|s
  · exact .inl ⟨m,hm,⟨φ.symm.trans p⟩⟩
  · exact .inr (.inl (q.map fun p => φ.symm.trans p))
  · exact .inr (.inr (.inl (r.map fun p => φ.symm.trans p)))
  · exact .inr (.inr (.inr (s.map fun p => φ.symm.trans p)))

theorem finite_change (φ : A ≃ₐ[k] B) :
    Module.Finite k A ↔ Module.Finite k B := by
  constructor
  · intro h
    exact Module.Finite.of_surjective φ.toLinearEquiv.toLinearMap φ.surjective
  · intro h
    exact Module.Finite.of_surjective φ.symm.toLinearEquiv.toLinearMap φ.symm.surjective

variable {T U M N : Type} [CommRing T] [CommRing U]
  [AddCommGroup M] [AddCommGroup N] [Module T M] [Module U N]
  [Algebra k T] [Algebra k U] [Module k M] [Module k N]
  [IsScalarTower k T M] [IsScalarTower k U N]
  [IsNoetherianRing T] [IsLocalRing T] [IsDomain T]
  [IsNoetherianRing U] [IsLocalRing U] [IsDomain U]
  [Module.Finite T M] [Module.Finite U N]

theorem common_locus (φ : (C T M).A k ≃ₐ[k] (C U N).A k)
    (gd : ThreeBound T (Module.End T (T × M))ᵐᵒᵖ)
    (ge : ThreeBound U (Module.End U (U × N))ᵐᵒᵖ)
    (hM : FreeOnRegular T M) (hN : FreeOnRegular U N)
    (resT : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (resU : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U))) :
    Isolated T ↔ Isolated U :=
  (finite_iff_isolated gd hM k resT).symm.trans ((finite_change φ).trans
    (finite_iff_isolated ge hN k resU))

#print axioms listed_change
#print axioms common_locus
end HigherReconstruction.FiniteQuotient.Recognition
