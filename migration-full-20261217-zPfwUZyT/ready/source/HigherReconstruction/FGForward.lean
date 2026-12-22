import HigherReconstruction.FEGenerator

/-!
# A regular parameter system at the actual prime resolves its residue module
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


open Depth

theorem resolve_bound [IsNoetherianRing S] [Module.Finite S M] {n : ℕ}
    (h : Bound S n M) : Resolution S S M n := by
  induction n generalizing M with
  | zero =>
    rw [Bound] at h
    letI := h
    exact .base _
  | succ n ih =>
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' S M
    let e := cover p hp
    exact .step e.i e.p e.inj e.onto e.exactness (ih (bound_step h e))

variable [IsDomain S] [IsNoetherianRing S] (P : Ideal S) [P.IsPrime]

attribute [local instance] localized_finite

/-- A regular sequence which generates the maximal ideal in S_P. -/
def regularSystem : Prop :=
  letI := localPrime P (loc P)
  ∃ l : List (loc P), ideal l = maximalIdeal (loc P) ∧ Weak (loc P) l

theorem regularAt_of_system (r : regularSystem P) : RegularAt P := by
  letI := localPrime P (loc P)
  letI := noeth P.primeCompl
  obtain ⟨l,hg,hr⟩ := r
  exact ⟨l.length,resolve_bound (dimension l hg hr)⟩

variable [Module.Finite S M] {T : Type u} [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
  [IsDomain T] [Algebra T S] [IsLocalRing S] {d : ℕ}

theorem regular_free (h : Hyp T S) (p : Parameters T (d+1))
    (mcm : AtLeast S (S × M) d) (r : regularSystem P) :
    Module.Free (loc P) (LocalizedModule P.primeCompl M) :=
  free_generator h p mcm P (regularAt_of_system P r)

#print axioms resolve_bound
#print axioms regularAt_of_system
#print axioms regular_free
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

