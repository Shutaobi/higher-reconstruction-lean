import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordGrade21
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Split the actual finite clean-word coefficients into their integer
degree fibers. The two coefficient formulas certify the underlying
word and its degree; there is no product completion. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {k : Type} [Field k] {J : ℤ → Type}

abbrev NormalizedCobDegreeFiber21 (u : Sigma J) (n : ℤ) :=
  {w : FreeMonoid (CleanBlock21 u) // normalizedCobCleanDegree21 u w = n}

def normalizedCobDegreeIndexEquiv21 (u : Sigma J) :
    FreeMonoid (CleanBlock21 u) ≃ (Σ n : ℤ, NormalizedCobDegreeFiber21 u n) where
  toFun w := ⟨normalizedCobCleanDegree21 u w,⟨w,rfl⟩⟩
  invFun w := w.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨n,⟨w,h⟩⟩
    subst n
    rfl

def normalizedCobDegreeFinsupp21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u ≃ₗ[k]
      ((Σ n : ℤ, NormalizedCobDegreeFiber21 u n) →₀ k) :=
  (normalizedCobCleanWordCoordinates21 k u).toLinearEquiv.trans
    (Finsupp.domLCongr (normalizedCobDegreeIndexEquiv21 u))

theorem normalizedCobDegreeFinsupp_apply21 (u : Sigma J) (x : NormalizedBlockAlgebra21 k u)
    (n : ℤ) (w : NormalizedCobDegreeFiber21 u n) :
    normalizedCobDegreeFinsupp21 k u x ⟨n,w⟩ = normalizedCobCleanWordCoordinates21 k u x w.val :=
  Finsupp.equivMapDomain_apply (normalizedCobDegreeIndexEquiv21 u)
    (normalizedCobCleanWordCoordinates21 k u x) ⟨n,w⟩

def normalizedCobDegreeFibers21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u ≃ₗ[k] (Π₀ n : ℤ, NormalizedCobDegreeFiber21 u n →₀ k) :=
  (normalizedCobDegreeFinsupp21 k u).trans (sigmaFinsuppLequivDFinsupp k)

theorem normalizedCobDegreeFibers_apply21 (u : Sigma J) (x : NormalizedBlockAlgebra21 k u)
    (n : ℤ) (w : NormalizedCobDegreeFiber21 u n) :
    normalizedCobDegreeFibers21 k u x n w = normalizedCobCleanWordCoordinates21 k u x w.val := by
  change Finsupp.split (normalizedCobDegreeFinsupp21 k u x) n w = _
  rw [Finsupp.split_apply,normalizedCobDegreeFinsupp_apply21]

theorem normalizedCobDegreeFibers_symm_apply21 (u : Sigma J)
    (f : Π₀ n : ℤ, NormalizedCobDegreeFiber21 u n →₀ k) (w : FreeMonoid (CleanBlock21 u)) :
    normalizedCobCleanWordCoordinates21 k u ((normalizedCobDegreeFibers21 k u).symm f) w =
      f (normalizedCobCleanDegree21 u w) ⟨w,rfl⟩ := by
  have h := normalizedCobDegreeFibers_apply21 u ((normalizedCobDegreeFibers21 k u).symm f)
    (normalizedCobCleanDegree21 u w) ⟨w,rfl⟩
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

#print axioms normalizedCobDegreeIndexEquiv21
#print axioms normalizedCobDegreeFinsupp_apply21
#print axioms normalizedCobDegreeFibers21
#print axioms normalizedCobDegreeFibers_apply21
#print axioms normalizedCobDegreeFibers_symm_apply21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
