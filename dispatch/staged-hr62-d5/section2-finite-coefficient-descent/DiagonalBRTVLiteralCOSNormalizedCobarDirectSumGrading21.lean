import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDegreeFibers21
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.DirectSum.Module

/-! The normalized quotient's actual finite degree decomposition.
Each fiber is the literal homogeneous submodule, and the direct sum
injection of that submodule returns its original included element. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
open scoped DirectSum
variable {k : Type} [Field k] {J : ℤ → Type}

def normalizedCobIntegralWordsEquiv21 (k : Type) [Field k] (u : Sigma J) (n : ℤ) :
    ↥(normalizedCobIntegralPiece21 k u n) ≃ₗ[k]
      ↥(BarTriangular.Homogeneous k (normalizedCobCleanBlockDegree21 (u:=u)) n) where
  toFun x := ⟨normalizedCobCleanWordCoordinates21 k u x.val,x.property⟩
  invFun w := ⟨(normalizedCobCleanWordCoordinates21 k u).symm w.val,by
    change normalizedCobCleanWordCoordinates21 k u
      ((normalizedCobCleanWordCoordinates21 k u).symm w.val) ∈
        BarTriangular.Homogeneous k normalizedCobCleanBlockDegree21 n
    rw [AlgEquiv.apply_symm_apply]
    exact w.property⟩
  left_inv x := Subtype.ext ((normalizedCobCleanWordCoordinates21 k u).symm_apply_apply x.val)
  right_inv w := Subtype.ext ((normalizedCobCleanWordCoordinates21 k u).apply_symm_apply w.val)
  map_add' x y := Subtype.ext (map_add (normalizedCobCleanWordCoordinates21 k u) x.val y.val)
  map_smul' c x := Subtype.ext
    ((normalizedCobCleanWordCoordinates21 k u).toLinearEquiv.map_smul c x.val)

def normalizedCobIntegralFiberEquiv21 (k : Type) [Field k] (u : Sigma J) (n : ℤ) :
    ↥(normalizedCobIntegralPiece21 k u n) ≃ₗ[k] (NormalizedCobDegreeFiber21 u n →₀ k) :=
  (normalizedCobIntegralWordsEquiv21 k u n).trans
    (Finsupp.supportedEquivFinsupp (M:=k) (R:=k)
      {w : FreeMonoid (CleanBlock21 u) | normalizedCobCleanDegree21 u w = n})

theorem normalizedCobIntegralFiberEquiv_apply21 (u : Sigma J) (n : ℤ)
    (x : normalizedCobIntegralPiece21 k u n) (w : NormalizedCobDegreeFiber21 u n) :
    normalizedCobIntegralFiberEquiv21 k u n x w = normalizedCobCleanWordCoordinates21 k u x.val w.val :=
  rfl

def normalizedCobDirectSumEquiv21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u ≃ₗ[k] (⨁ n : ℤ, ↥(normalizedCobIntegralPiece21 k u n)) :=
  (normalizedCobDegreeFibers21 k u).trans
    (DFinsupp.mapRange.linearEquiv fun n => (normalizedCobIntegralFiberEquiv21 k u n).symm)

theorem normalizedCobDirectSumEquiv_coeff21 (u : Sigma J) (x : NormalizedBlockAlgebra21 k u)
    (n : ℤ) (w : NormalizedCobDegreeFiber21 u n) :
    normalizedCobCleanWordCoordinates21 k u ((normalizedCobDirectSumEquiv21 k u x) n).val w.val =
      normalizedCobCleanWordCoordinates21 k u x w.val := by
  have h : normalizedCobIntegralFiberEquiv21 k u n ((normalizedCobDirectSumEquiv21 k u x) n) =
      normalizedCobDegreeFibers21 k u x n :=
    (normalizedCobIntegralFiberEquiv21 k u n).apply_symm_apply (normalizedCobDegreeFibers21 k u x n)
  calc
    _ = normalizedCobIntegralFiberEquiv21 k u n ((normalizedCobDirectSumEquiv21 k u x) n) w :=
      (normalizedCobIntegralFiberEquiv_apply21 u n _ w).symm
    _ = normalizedCobDegreeFibers21 k u x n w :=
      congrArg (fun f : NormalizedCobDegreeFiber21 u n →₀ k => f w) h
    _ = _ := normalizedCobDegreeFibers_apply21 u x n w

theorem normalizedCobDirectSumEquiv_onPiece21 (u : Sigma J) (n : ℤ)
    (x : normalizedCobIntegralPiece21 k u n) :
    normalizedCobDirectSumEquiv21 k u x.val =
      DirectSum.of (fun i : ℤ => ↥(normalizedCobIntegralPiece21 k u i)) n x := by
  apply DirectSum.ext
  intro i
  by_cases e : i = n
  · subst i
    rw [DirectSum.of_eq_same]
    apply (normalizedCobIntegralFiberEquiv21 k u n).injective
    apply Finsupp.ext
    intro w
    simp only [normalizedCobIntegralFiberEquiv_apply21,normalizedCobDirectSumEquiv_coeff21]
  · rw [DirectSum.of_eq_of_ne _ _ _ e]
    apply (normalizedCobIntegralFiberEquiv21 k u i).injective
    apply Finsupp.ext
    intro w
    rw [map_zero,Finsupp.zero_apply,normalizedCobIntegralFiberEquiv_apply21,
      normalizedCobDirectSumEquiv_coeff21]
    by_contra hn
    have h := (mem_normalizedCobIntegralPiece21 u n x.val).mp x.property w.val
      (Finsupp.mem_support_iff.mpr hn)
    exact e (w.property.symm.trans h)

#print axioms normalizedCobIntegralFiberEquiv_apply21
#print axioms normalizedCobDirectSumEquiv21
#print axioms normalizedCobDirectSumEquiv_coeff21
#print axioms normalizedCobDirectSumEquiv_onPiece21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
