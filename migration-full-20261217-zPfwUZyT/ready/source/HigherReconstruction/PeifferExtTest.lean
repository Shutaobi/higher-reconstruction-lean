import HigherReconstruction.PeifferExtShift

/-! # Projective dimension detected on cyclic quotients
The same sequence of explicit cosyzygies is tested on every cyclic
quotient. Baer's criterion, not any finiteness of arbitrary resolutions,
then gives the projective-dimension bound for all modules. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A K P X M : Type u} [Ring A]
  [AddCommGroup K] [Module A K] [AddCommGroup P] [Module A P]
  [AddCommGroup X] [Module A X] [AddCommGroup M] [Module A M]

namespace ExtTest
structure Object (A : Type u) [Ring A] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module A V]

attribute [instance] Object.add Object.mod
variable (k : Type u) [Field k] [Algebra k A]

def inc (Q : Object A) : Embedding A Q.V := enough k A Q.V

def shiftObj (Q : Object A) : Object A where
  V := (inc k Q).C

def Test (A : Type u) [Ring A] [Algebra k A] (n : ℕ)
    (X : Type u) [AddCommGroup X] [Module A X] : Prop :=
  ∀ Q : Object A, (inc k ((shiftObj k)^[n] Q)).Lifts X

theorem shift [Module.Projective A P] (n : ℕ)
    (i : K →ₗ[A] P) (p : P →ₗ[A] X) (inj : Function.Injective i)
    (onto : Function.Surjective p) (e : ∀ y, p y = 0 ↔ ∃ x, i x = y) :
    Test k A (n+1) X ↔ Test k A n K := by
  unfold Test
  apply forall_congr'
  intro Q
  rw [Function.iterate_succ_apply']
  exact (inc k ((shiftObj k)^[n] Q)).shift i p inj onto e (inc k (shiftObj k ((shiftObj k)^[n] Q)))

theorem cyclic (n : ℕ) (h : ∀ I : Ideal A, Test k A n (A ⧸ I)) :
    Test k A n X := by
  intro Q
  let D := inc k ((shiftObj k)^[n] Q)
  exact D.injective_lifts (D.baer fun I => h I Q)

theorem low (t : Test k A 0 X) : Module.Projective A X := by
  let p : (X →₀ A) →ₗ[A] X := Finsupp.linearCombination A id
  have onto : Function.Surjective p := fun x => ⟨Finsupp.single x 1,by simp [p]⟩
  let L := LinearMap.ker p
  have eq (y) : p y = 0 ↔ ∃ x, L.subtype x = y :=
    ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
  let Q : Object A := { V := L }
  exact Embedding.projective_of_split_kernel p onto
    (((inc k Q).iff_extends L.subtype p L.subtype_injective onto eq).mp (t Q))

theorem syzygy (n : ℕ) (t : Test k A n X) : Syzygy A n X := by
  induction n generalizing X with
  | zero => exact low k t
  | succ n ih =>
    intro P _ _ _ p hp
    let L := LinearMap.ker p
    have eq (y) : p y = 0 ↔ ∃ x, L.subtype x = y :=
      ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
    exact ih ((shift k n L.subtype p L.subtype_injective hp eq).mp t)

#print axioms shift
#print axioms cyclic
#print axioms syzygy
end ExtTest
end HigherReconstruction.FiniteQuotient

