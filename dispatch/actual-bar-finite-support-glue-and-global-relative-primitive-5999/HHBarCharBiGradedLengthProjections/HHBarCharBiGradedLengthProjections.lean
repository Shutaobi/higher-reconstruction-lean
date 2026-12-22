import HigherReconstruction.HHBarCharBiLengthGraded

/-! The actual length projections and finite exhaustion in each original
bar degree. These are graded splittings; they are not asserted to be
chain splittings. The input has finite word support, while the space
of all algebraic cochains is not restricted to finite arity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

def projectAlgebraicBarLength (n : ℕ) (q : ℤ) : Module.End k ((bar D).X q) :=
  LinearMap.codRestrict (piece k g q)
    ((lengthPick (n+2)).comp (piece k g q).subtype) (fun z => lengthPick_preservesPiece (n+2) z.property)

theorem projectAlgebraicBarLength_val (n : ℕ) {q : ℤ} (z : (bar D).X q) :
    (projectAlgebraicBarLength D n q z).val = lengthPick (n+2) z.val := rfl

theorem projectAlgebraicBarLength_idempotent (n : ℕ) {q : ℤ} (z : (bar D).X q) :
    projectAlgebraicBarLength D n q (projectAlgebraicBarLength D n q z) =
      projectAlgebraicBarLength D n q z :=
  Subtype.ext (lengthPick_fixed (lengthPick_supported (n+2) z.val))

theorem projectAlgebraicBarLength_killsPrevious (n : ℕ) {q : ℤ} {z : (bar D).X q}
    (hz : z ∈ algebraicBarLength D n q) : projectAlgebraicBarLength D (n+1) q z = 0 :=
  Subtype.ext (lengthPick_lower_zero (n:=n+1) hz)

theorem projectAlgebraicBarLength_remainder (n : ℕ) {q : ℤ} {z : (bar D).X q}
    (hz : z ∈ algebraicBarLength D (n+1) q) :
    z - projectAlgebraicBarLength D (n+1) q z ∈ algebraicBarLength D n q :=
  lengthPick_remainder (n:=n+1) hz

theorem algebraicBarLength_exhaustive_native {q : ℤ} (z : (bar D).X q) :
    ∃ n : ℕ, z ∈ algebraicBarLength D n q := by
  let s := z.val.support
  let wlen := fun w : FreeMonoid A => (FreeMonoid.toList w).length
  refine ⟨s.sup wlen, (Finsupp.mem_supported k z.val).mpr (fun w hw => ?_)⟩
  have h : wlen w ≤ s.sup wlen := Finset.le_sup (f:=wlen) hw
  exact h.trans (by omega)

#print axioms projectAlgebraicBarLength_idempotent
#print axioms projectAlgebraicBarLength_remainder
#print axioms algebraicBarLength_exhaustive_native
end HigherReconstruction.Characteristic.DiagonalBar
