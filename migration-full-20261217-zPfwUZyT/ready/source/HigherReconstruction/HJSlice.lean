import HigherReconstruction.HJFinite
import HigherReconstruction.HJProduct

/-!
# Syzygy multiset substitution via lifted covers and Schanuel
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
set_option maxHeartbeats 1400000
attribute [local instance] finite_pair



/-- A single free cover, with ordinary decomposition of its kernel. -/
def First (R : Type u) [CommRing R] (A : V → Type u) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] (M : Type u) [AddCommGroup M] [Module R M] (l : List V) : Prop :=
  ∃ (N P : Type u) (_ : AddCommGroup N) (_ : Module R N)
    (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Free R P) (_ : Module.Finite R P),
    Nonempty (Slice R N P M) ∧ Form R A N l

variable {l r : List V}

theorem First.add (h : First R A M l) (k : First R A N r) :
    First R A (M × N) (l++r) := by
  obtain ⟨L,P,_,_,_,_,_,_,⟨a⟩,x⟩ := h
  obtain ⟨L',P',_,_,_,_,_,_,⟨b⟩,y⟩ := k
  exact ⟨L × L',P × P',inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨pairCover a b⟩,x.prod y⟩

theorem First.move (e : M ≃ₗ[R] N) (h : First R A M l) : First R A N l := by
  obtain ⟨L,P,_,_,_,_,_,_,⟨a⟩,x⟩ := h
  exact ⟨L,P,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨transport a e⟩,x⟩

/-- Any ordinary decomposition is sent to multiset substitution by Ω. -/
theorem apply_first (κ : V → List V) (h : ∀ i, First R A (A i) (κ i))
    (d : Form R A M l) : First R A M (l.flatMap κ) := by
  induction d with
  | free M =>
    exact ⟨Fin 0 → R,M,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,⟨trivialCover R M⟩,Form.free _⟩
  | term i => simpa using h i
  | prod _ _ a b =>
    rw [List.flatMap_append]
    exact a.add b
  | via e _ a => exact a.move e

theorem First.unique (u : Unique R A) (h : First R A M l) (k : First R A M r) :
    l.Perm r := by
  obtain ⟨L,P,_,_,_,_,_,_,⟨a⟩,x⟩ := h
  obtain ⟨L',P',_,_,_,_,_,_,⟨b⟩,y⟩ := k
  obtain ⟨e⟩ := a.schanuel b
  have j := u (L' × P) _ _ (Form.via e (x.prod (Form.free P'))) (y.prod (Form.free P))
  simpa using j

#print axioms First.add
#print axioms apply_first
#print axioms First.unique

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

