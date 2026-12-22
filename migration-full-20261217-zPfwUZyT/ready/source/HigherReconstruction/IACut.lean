import HigherReconstruction.IAColumns

/-!
# Regular central reductions of finite free left modules, with no commutativity on the algebra
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 22000
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {t : R} {ρ : A →+* B}


variable {n : ℕ}

/-- Reduction of a possibly noncommutative algebra by a central regular parameter. -/
structure Cut (t : R) (ρ : A →+* B) : Prop where
  onto : Function.Surjective ρ
  ker : ∀ a, ρ a = 0 ↔ ∃ b, t • b = a
  reg : ∀ a : A, t • a = 0 → a = 0

namespace Cut
variable (h : Cut t ρ)
include h

theorem onto_cols : Function.Surjective (cols ρ n) := by
  intro b
  choose a ha using fun i => h.onto (b i)
  exact ⟨a,funext ha⟩

theorem ker_cols (a : Fin n → A) :
    cols ρ n a = 0 ↔ ∃ b, t • b = a := by
  constructor
  · intro e
    choose b hb using fun i => (h.ker (a i)).mp (congrFun e i)
    exact ⟨b,funext hb⟩
  · rintro ⟨b,rfl⟩
    exact funext fun i => (h.ker _).mpr ⟨b i,rfl⟩

theorem reg_cols (a : Fin n → A) (e : t • a = 0) : a = 0 :=
  funext fun i => h.reg (a i) (congrFun e i)

end Cut

#print axioms Cut.onto_cols
#print axioms Cut.ker_cols
#print axioms Cut.reg_cols

end HigherReconstruction.FiniteQuotient.Central

