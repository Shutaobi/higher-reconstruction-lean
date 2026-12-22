import HigherReconstruction.D5GeoMOVMatrix

/-!
An explicit finite homogeneous Hilbert statement, for the ordinary
preprojective algebra of the undeformed D₅ quiver. The externally
cited polynomial identity is cleared on the right; no evaluation at
one, dimensions of corners or choice of lift enter the input.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace MOV
universe u
variable {K P : Type u} [Field K] [Ring P] [Algebra K P] (D : Diagram (0 : Weyl.Vec K) P)

def series {n : ℕ} (pieces : V → V → Fin n → Submodule K P)
    (i j : V) (z : ℤ) : ℤ :=
  ∑ q : Fin n, (Module.finrank K (pieces i j q) : ℤ)*z^q.val

/-- The MOV Hilbert series input in denominator-cleared form. -/
structure Hilbert where
  n : ℕ
  pieces : V → V → Fin n → Submodule K P
  grading : ∀ i j, (∀ q, pieces i j q) ≃ₗ[K] block D i j
  graded_sum : ∀ i j x, ((grading i j) x).val = ∑ q, (x q).val
  mov : ∀ (z : ℤ) (i j : V),
    series pieces i j z*(1+z^2) - z*adjacent (fun r => series pieces i r z) j =
    (if i=j then 1 else 0)+(if i=reflect j then z^8 else 0)

variable [Module.Finite K P] {D} (h : Hilbert D)

theorem at_one (i j : V) : series h.pieces i j 1 = (dim D i j : ℤ) := by
  rw [dim,← (h.grading i j).finrank_eq,Module.finrank_pi_fintype]
  simp [series]

theorem equation (h : Hilbert D) : Equation (dim D) := by
  intro i j
  have g := h.mov 1 i j
  simp only [at_one,one_pow,one_mul] at g
  omega

theorem matrix (h : Hilbert D) : dim D = table := determine (equation h)

theorem special (h : Hilbert D) (one : ∑ i, D.E i=1) :
    Module.finrank K P = 60 ∧ Module.finrank K (row D 1) = 14 ∧
    Module.finrank K (col D 1) = 14 := counts D one (equation h)

end MOV
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
