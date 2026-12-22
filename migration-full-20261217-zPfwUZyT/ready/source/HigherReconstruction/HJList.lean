import HigherReconstruction.GVStable
import HigherReconstruction.FGPull

/-!
# McKay labels record ordinary direct sums, ignoring finite free summands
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



/-- An actual module isomorphism and finite binary direct sum certificate,
not a stable or periodic-category isomorphism. Only free summands
contribute the empty list. -/
inductive Form (R : Type u) [CommRing R] (A : V → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    (M : Type u) → [AddCommGroup M] → [Module R M] → List V → Prop where
  | free (M : Type u) [AddCommGroup M] [Module R M] [Module.Free R M]
      [Module.Finite R M] : Form R A M []
  | term (i : V) : Form R A (A i) [i]
  | prod {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      {l r : List V} (h : Form R A M l) (k : Form R A N r) : Form R A (M × N) (l++r)
  | via {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (e : M ≃ₗ[R] N) {l : List V} (h : Form R A M l) : Form R A N l

/-- Uniqueness of the multiplicities in ordinary Krull–Schmidt
decomposition. It is useful even before any syzygy is chosen. -/
def Unique (R : Type u) [CommRing R] (A : V → Type u) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] (l r : List V),
    Form R A M l → Form R A M r → l.Perm r

#print axioms Form
#print axioms Unique

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

