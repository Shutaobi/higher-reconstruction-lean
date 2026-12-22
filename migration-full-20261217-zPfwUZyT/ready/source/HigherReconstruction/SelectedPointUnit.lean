import HigherReconstruction.DiagonalSelectedIncidence
import Mathlib.Data.Fintype.EquivFin

/-! Literal finite degree slices and labeled strict unit at the already
selected object of the common table; no reselected endomorphism model. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
universe u v w z
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {O : Type z}
variable (H : Incidence A O) (x : O)

def degreeLabel (g : A → ℤ) (n : ℤ) :=
  {a : HomLabel H x x // g a.val = n}

def degreeEmbedding (g : A → ℤ) (n : ℤ) :
    degreeLabel H x g n ↪ {a : A // g a = n} where
  toFun a := ⟨a.val.val,a.property⟩
  inj' _ _ e := Subtype.ext (Subtype.ext (congrArg (fun y : {a : A // g a = n} => y.val) e))

/-- A chosen degreewise basis finite in each degree remains such after literal
  diagonal incidence filtering, without requiring the set of shifts finite. -/
def degreeFintype (g : A → ℤ) (n : ℤ) [Fintype {a : A // g a = n}] :
    Fintype (degreeLabel H x g n) :=
  Fintype.ofInjective _ (degreeEmbedding H x g n).injective

variable (u₀ : HomLabel H x x) (m : Ops k A)

theorem restrict_single (a : HomLabel H x x) (s : k) :
    restrictRow H x x (Finsupp.single a.val s) = Finsupp.single a s := by
  classical
  ext b
  change Finsupp.single a.val s b.val = Finsupp.single a s b
  by_cases e : a = b
  · subst b
    simp
  · have e' : a.val ≠ b.val := fun z => e (Subtype.ext z)
    simp [Ne.symm e,Ne.symm e']

/-- All zero rows containing the literal chosen unit, except the binary
ones, survive on the diagonal. This includes the unary unit differential;
it makes no assertion on the empty word in a curved category. -/
theorem atObject_unit_zero
    (w : List (HomLabel H x x)) (a : u₀ ∈ w) (b : w.length ≠ 2)
    (zero : ∀ l : List A, u₀.val ∈ l → l.length ≠ 2 → m l = 0) :
    atObject H x m w = 0 := by
  change restrictRow H x x (m (w.map Subtype.val)) = 0
  rw [zero _ (List.mem_map_of_mem a) (by simpa using b)]
  rfl

/-- Transport the *existing* signed unit on all two-input rows; the coefficient
sign is supplied by the chosen suspension convention, never rebuilt via a
different model or by forgetting the object tags. -/
theorem atObject_unit_two (a : HomLabel H x x) (left right : k)
    (hl : m [u₀.val,a.val] = Finsupp.single a.val left)
    (hr : m [a.val,u₀.val] = Finsupp.single a.val right) :
    atObject H x m [u₀,a] = Finsupp.single a left ∧
    atObject H x m [a,u₀] = Finsupp.single a right := by
  constructor
  · change restrictRow H x x (m [u₀.val,a.val]) = _
    rw [hl,restrict_single]
  · change restrictRow H x x (m [a.val,u₀.val]) = _
    rw [hr,restrict_single]

/-- The corner incidence check is literally reflected along any field map. -/
theorem atObject_incidence_iff (f : k →+* h) :
    (∀ (w : List (HomLabel H x x)) a, a ∈ ((ops f m) (w.map Subtype.val)).support →
      H.source a = x ∧ H.target a = x) ↔
    (∀ (w : List (HomLabel H x x)) a, a ∈ (m (w.map Subtype.val)).support →
      H.source a = x ∧ H.target a = x) := by
  simp only [ops,row_support]

#print axioms atObject_incidence_iff
#print axioms degreeFintype
#print axioms atObject_unit_zero
#print axioms atObject_unit_two
end HigherReconstruction.ContactDescent.Small.SelectedCells
