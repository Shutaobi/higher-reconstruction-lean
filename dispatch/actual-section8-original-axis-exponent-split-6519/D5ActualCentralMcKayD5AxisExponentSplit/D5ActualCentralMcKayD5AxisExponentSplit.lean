import HigherReconstruction.D5GeoCoordinates

/-! Split the exponents on the literal original formal three-axis
chart, taking x out and keeping the order u, z on the remaining two
axes. This is only an additive equivalence of coefficient indices. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

def originalD5AxisUZExponent (n : Chart.Axis →₀ ℕ) : Bool →₀ ℕ :=
  Finsupp.single false (n Chart.Axis.u) + Finsupp.single true (n Chart.Axis.z)

def originalD5AxisJoinExponent (m : ℕ) (n : Bool →₀ ℕ) : Chart.Axis →₀ ℕ :=
  Finsupp.single Chart.Axis.x m + Finsupp.single Chart.Axis.u (n false) +
    Finsupp.single Chart.Axis.z (n true)

def originalD5AxisExponentSplit : (Chart.Axis →₀ ℕ) ≃+ ℕ × (Bool →₀ ℕ) where
  toFun n := (n Chart.Axis.x, originalD5AxisUZExponent n)
  invFun p := originalD5AxisJoinExponent p.1 p.2
  left_inv n := by
    apply Finsupp.ext
    intro j
    cases j <;> simp [originalD5AxisJoinExponent, originalD5AxisUZExponent]
  right_inv p := by
    apply Prod.ext
    · simp [originalD5AxisJoinExponent]
    · apply Finsupp.ext
      intro j
      cases j <;> simp [originalD5AxisJoinExponent, originalD5AxisUZExponent]
  map_add' n m := by
    apply Prod.ext
    · rfl
    · apply Finsupp.ext
      intro j
      cases j <;> simp [originalD5AxisUZExponent]

theorem originalD5AxisExponentSplit_x (n : Chart.Axis →₀ ℕ) :
    (originalD5AxisExponentSplit n).1 = n Chart.Axis.x := rfl

theorem originalD5AxisExponentSplit_u (n : Chart.Axis →₀ ℕ) :
    (originalD5AxisExponentSplit n).2 false = n Chart.Axis.u := by
  change originalD5AxisUZExponent n false = n Chart.Axis.u
  simp [originalD5AxisUZExponent]

theorem originalD5AxisExponentSplit_z (n : Chart.Axis →₀ ℕ) :
    (originalD5AxisExponentSplit n).2 true = n Chart.Axis.z := by
  change originalD5AxisUZExponent n true = n Chart.Axis.z
  simp [originalD5AxisUZExponent]

theorem originalD5AxisExponentSplit_symm_reads (m : ℕ) (n : Bool →₀ ℕ) :
    originalD5AxisExponentSplit.symm (m,n) Chart.Axis.x = m ∧
      originalD5AxisExponentSplit.symm (m,n) Chart.Axis.u = n false ∧
      originalD5AxisExponentSplit.symm (m,n) Chart.Axis.z = n true := by
  change originalD5AxisJoinExponent m n Chart.Axis.x = m ∧
    originalD5AxisJoinExponent m n Chart.Axis.u = n false ∧
    originalD5AxisJoinExponent m n Chart.Axis.z = n true
  simp [originalD5AxisJoinExponent]

#print axioms originalD5AxisExponentSplit
#print axioms originalD5AxisExponentSplit_x
#print axioms originalD5AxisExponentSplit_u
#print axioms originalD5AxisExponentSplit_z
#print axioms originalD5AxisExponentSplit_symm_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
