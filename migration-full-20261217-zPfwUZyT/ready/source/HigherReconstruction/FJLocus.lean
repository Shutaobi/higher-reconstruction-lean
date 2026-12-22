import HigherReconstruction.FJSerre

/-!
# Geometric regular systems detect the exact support of the ordinary algebra
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


open Depth ResidueDual.Series Standard
attribute [local instance] localized_finite

variable [IsDomain S] [IsNoetherianRing S]

theorem regular_iff_system (P : Ideal S) [P.IsPrime] : RegularAt P ↔ regularSystem P := by
  refine ⟨?_,regularAt_of_system P⟩
  letI := localPrime P (loc P)
  letI := noeth P.primeCompl
  rintro ⟨n,h⟩
  have b := Depth.bound_congr (residueEquiv P) n (bound_of_res h)
  obtain ⟨s,_,gen,r⟩ := system_of_bound b
  exact ⟨s,gen,r⟩

variable [IsLocalRing S] [Module.Finite S M]
  {T : Type u} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [IsDomain T] [Algebra T S]
  {d : ℕ} (h : Hyp T S) (p : Parameters T (d+1)) (mcm : AtLeast S (S × M) d)
  (k : Type u) [Field k] [Algebra k S] [Module k M] [IsScalarTower k S M]
  (gd : ThreeBound S (Module.End S (S × M))ᵐᵒᵖ)

include h p mcm gd

theorem support_system (P : Ideal S) [P.IsPrime] :
    supportIdeal S ((C S M).A k) ≤ P ↔ ¬regularSystem P :=
  (support_generator h p mcm k gd P).trans (not_congr (regular_iff_system P))

theorem finite_system (res : Function.Surjective (algebraMap k (S ⧸ maximalIdeal S))) :
    Module.Finite k ((C S M).A k) ↔
      ∀ (P : Ideal S) [P.IsPrime], P ≠ maximalIdeal S → regularSystem P := by
  rw [isolated_generator h p mcm k gd res]
  exact ⟨fun u P hp ne => (regular_iff_system P).mp (u P ne),
    fun u P hp ne => (regular_iff_system P).mpr (u P ne)⟩

#print axioms regular_iff_system
#print axioms support_system
#print axioms finite_system
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

