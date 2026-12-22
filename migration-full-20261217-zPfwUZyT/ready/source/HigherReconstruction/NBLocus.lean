import HigherReconstruction.NBResolve

/-!
# The support of the ordinary algebra detects the homological singular locus
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

attribute [local instance] localized_finite

variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]

/-- Auslander–Buchsbaum–Serre's homological convention for regularity at P:
the localized residue field has a finite projective resolution. -/
def RegularAt (P : Ideal T) [P.IsPrime] : Prop :=
  ∃ n, Resolution (Localization P.primeCompl) (Localization P.primeCompl)
    (LocalizedModule P.primeCompl (T ⧸ P)) n

/-- MCM localization and Auslander–Buchsbaum are invoked only in this direction. -/
def FreeOnRegular (T M : Type u) [CommRing T] [AddCommGroup M] [Module T M] : Prop :=
  ∀ (P : Ideal T) [P.IsPrime], RegularAt P →
    Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl M)

def Isolated (T : Type u) [CommRing T] [IsLocalRing T] : Prop :=
  ∀ (P : Ideal T) [P.IsPrime], P ≠ maximalIdeal T → RegularAt P

variable [IsNoetherianRing T] [Module.Finite T M]
    (gd : ThreeBound T (Module.End T (T × M))ᵐᵒᵖ) (hM : FreeOnRegular T M)

include gd in
theorem regular_of_free (P : Ideal T) [P.IsPrime]
    (hf : Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl M)) :
    RegularAt P := by
  haveI : Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl (T × M)) :=
    Module.Free.of_equiv (directEquiv M P.primeCompl).symm
  obtain ⟨n,_,r⟩ := every_module P.primeCompl (C T M) gd (T ⧸ P)
  exact ⟨n,r⟩

include gd hM in
theorem regular_iff_free (P : Ideal T) [P.IsPrime] :
    RegularAt P ↔ Module.Free (Localization P.primeCompl) (LocalizedModule P.primeCompl M) :=
  ⟨hM P,regular_of_free gd P⟩

variable (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M] [IsDomain T]

include gd hM in
theorem support_singular (P : Ideal T) [P.IsPrime] :
    supportIdeal T ((C T M).A k) ≤ P ↔ ¬ RegularAt P :=
  (support_iff k P).trans (not_congr (regular_iff_free gd hM P).symm)

variable [IsLocalRing T]

include gd hM in
theorem finite_iff_isolated (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    Module.Finite k ((C T M).A k) ↔ Isolated T := by
  rw [finite_iff k res]
  exact ⟨fun f P _ hp => regular_of_free gd P (f P hp),fun h P _ hp => hM P (h P hp)⟩

#print axioms regular_of_free
#print axioms support_singular
#print axioms finite_iff_isolated
end HigherReconstruction.FiniteQuotient.Recognition
