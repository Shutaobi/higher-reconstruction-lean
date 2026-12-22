import HigherReconstruction.FEResult

/-!
# From the MCM tilting generator to the ordinary algebra's singular support
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module R M]
  {m n : ℕ}


open IsLocalRing Depth ResidueDual.Series Standard
attribute [local instance] localized_finite

variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Module.Finite R M]
  {d : ℕ} (h : Hyp S R) (p : Parameters S (d+1)) (mcm : AtLeast R (R × M) d)

include h p mcm in
theorem free_generator : FreeOnRegular R M := by
  letI : Module S M := Module.compHom M (algebraMap S R)
  letI : IsScalarTower S R M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hs := free_mcm h p mcm
  intro P hp reg
  letI := localPrime P (loc P)
  letI := hs P reg
  letI := Module.Free.of_equiv (directEquiv M P.primeCompl)
  letI := Module.Projective.of_split
    (LinearMap.inr (loc P) (loc P) (LocalizedModule P.primeCompl M))
    (LinearMap.snd (loc P) (loc P) (LocalizedModule P.primeCompl M)) rfl
  exact free_projective

variable (k : Type u) [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]
    (gd : ThreeBound R (Module.End R (R × M))ᵐᵒᵖ)

include h p mcm gd in
theorem support_generator (P : Ideal R) [P.IsPrime] :
    supportIdeal R ((C R M).A k) ≤ P ↔ ¬ RegularAt P :=
  support_singular gd (free_generator h p mcm) k P

include h p mcm gd in
theorem isolated_generator
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))) :
    Module.Finite k ((C R M).A k) ↔ Isolated R :=
  finite_iff_isolated gd (free_generator h p mcm) k res

#print axioms free_generator
#print axioms support_generator
#print axioms isolated_generator
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

