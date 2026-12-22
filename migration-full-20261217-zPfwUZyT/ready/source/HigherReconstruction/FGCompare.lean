import HigherReconstruction.FGStable
import HigherReconstruction.FGPull

/-!
# Finite projective resolutions agree with the universal free-syzygy bound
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


variable [IsNoetherianRing S] [IsLocalRing S]

theorem bound_splice {n : ℕ} [Module.Finite S N] [Module.Finite S F] [Module.Projective S F]
    (e : Slice S N F M) (h : Bound S n N) : Bound S (n+1) M := by
  rw [Bound]
  intro Y G _ _ _ _ _ _ _ f
  letI : Module.Free S F := free_projective
  obtain ⟨b⟩ := f.schanuel e
  exact bound_factor (Depth.bound_congr b n (bound_add h))

theorem bound_of_res {T : Type u} [CommRing T] [Algebra T S] [Module T M]
    [IsScalarTower T S M] [Module.Finite T M] {n : ℕ}
    (r : Resolution T S M n) : Bound S n M := by
  induction r with
  | base M =>
    letI := Module.Finite.of_restrictScalars_finite T S M
    rw [Bound]
    exact free_projective
  | @step X P K _ _ _ _ _   _ _ _ _ _ _   _ _ _ _ _   i p inj onto exactness _ rest ih =>
    letI := Module.Finite.of_restrictScalars_finite T S P
    letI := Module.Finite.of_restrictScalars_finite T S K
    exact bound_splice ⟨i,p,inj,onto,exactness⟩ ih

theorem bound_iff_res [Module.Finite S M] (n : ℕ) :
    Bound S n M ↔ Resolution S S M n :=
  ⟨resolve_bound,bound_of_res⟩

#print axioms bound_splice
#print axioms bound_of_res
#print axioms bound_iff_res
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

