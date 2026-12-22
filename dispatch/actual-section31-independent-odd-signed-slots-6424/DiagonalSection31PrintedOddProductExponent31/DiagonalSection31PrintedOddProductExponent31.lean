import HigherReconstruction.ContactHKREuler
import HigherReconstruction.OddRoofDG

/-! A coefficient of the existing odd product may change its exterior
basis label, but its Laurent exponent is exactly the sum of the two
input exponents. The proof uses both original Clifford gradings, not
a parity-only statement and not a new multiplication. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedOddProductOrder31 (a b z : P.S × ℤ)
    (hz : z ∈ (P.odd.repr (P.odd a * P.odd b)).support) :
    P.size z.1 = P.size a.1 + P.size b.1 := by
  let T := P.oddFrame
  have h : P.odd a * P.odd b ∈ (oddLayers k I).slice (P.size a.1 + P.size b.1) :=
    exactC_mul (P.odd_order a) (P.odd_order b)
  by_contra ne
  apply Finsupp.mem_support_iff.mp hz
  change T.e z ≠ P.size a.1 + P.size b.1 at ne
  change T.basis.coord z (P.odd a * P.odd b) = 0
  rw [← T.coord z, LinearMap.comp_apply, Layers.project_slice _ _ h,
    if_neg (Ne.symm ne), map_zero]

theorem printedOddProductExponent31 (a b z : P.S × ℤ)
    (hz : z ∈ (P.odd.repr (P.odd a * P.odd b)).support) :
    z.2 = a.2 + b.2 := by
  have h := P.oddFrame.support (Clifford.grade_mul (P.odd_degree a) (P.odd_degree b)) z hz
  change wt true P.g z + 1 = (wt true P.g a + 1) + (wt true P.g b + 1) at h
  simp only [wt,step,one_mul,Palette.g] at h
  have e := printedOddProductOrder31 P a b z hz
  omega

theorem printedOddExpWeightMul31 (a b : P.S × ℤ) :
    expWeight (mu₁ P [a,b]) = ((a.2:k) + (b.2:k)) • mu₁ P [a,b] := by
  have h : expWeight (P.odd.repr (P.odd a * P.odd b)) =
      ((a.2:k) + (b.2:k)) • P.odd.repr (P.odd a * P.odd b) := by
    apply Finsupp.ext
    intro z
    rw [expWeight_apply,Finsupp.smul_apply,smul_eq_mul]
    by_cases hz : z ∈ (P.odd.repr (P.odd a * P.odd b)).support
    · rw [printedOddProductExponent31 P a b z hz, Int.cast_add]
    · rw [Finsupp.notMem_support_iff.mp hz,mul_zero,mul_zero]
  rw [mu₁,map_smul,h]
  exact smul_comm _ _ _

#print axioms printedOddProductOrder31
#print axioms printedOddProductExponent31
#print axioms printedOddExpWeightMul31
end HigherReconstruction.ContactFormal.HKR
