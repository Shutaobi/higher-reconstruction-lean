import D5ActualPublishedClosedFibreSameUFiniteFreeRetract
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The actual finite-free section retract of the same rho-tensored U
gives a scalar idempotent on the original fibre structure ring.
The matrix is exactly inclusion after projection, and its action is
read on every vector of the literal finite free coordinates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct BigOperators
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

structure NativeActualFibreWindowFreeSectionSplit (B M : Type u)
    [CommRing B] [AddCommGroup M] [Module B M] where
  n : ℕ
  inclusion : M →ₗ[B] (Fin n → B)
  projection : (Fin n → B) →ₗ[B] M
  split : projection.comp inclusion = LinearMap.id

namespace NativeActualFibreWindowFreeSectionSplit
variable {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M]
variable (S : NativeActualFibreWindowFreeSectionSplit B M)

def projector : Module.End B (Fin S.n → B) := S.inclusion.comp S.projection

theorem projector_idempotent : S.projector * S.projector = S.projector := by
  apply LinearMap.ext
  intro x
  change S.inclusion (S.projection (S.inclusion (S.projection x))) =
    S.inclusion (S.projection x)
  exact congrArg S.inclusion (DFunLike.congr_fun S.split (S.projection x))

def scalarMatrix : Matrix (Fin S.n) (Fin S.n) B :=
  LinearMap.toMatrixAlgEquiv (Pi.basisFun B (Fin S.n)) S.projector

theorem scalarMatrix_idempotent (j k : Fin S.n) :
    (∑ a : Fin S.n, S.scalarMatrix j a * S.scalarMatrix a k) = S.scalarMatrix j k := by
  let L := LinearMap.toMatrixAlgEquiv (Pi.basisFun B (Fin S.n))
  have h : S.scalarMatrix * S.scalarMatrix = S.scalarMatrix :=
    ((L.map_mul S.projector S.projector).symm).trans (congrArg L S.projector_idempotent)
  have hm : (S.scalarMatrix * S.scalarMatrix) j k = S.scalarMatrix j k :=
    congrArg (fun e : Matrix (Fin S.n) (Fin S.n) B => e j k) h
  rw [Matrix.mul_apply] at hm
  exact hm

theorem scalarMatrix_col (j k : Fin S.n) :
    S.scalarMatrix j k = S.projector (Pi.single k 1) j := by
  change LinearMap.toMatrixAlgEquiv (Pi.basisFun B (Fin S.n)) S.projector j k = _
  rw [LinearMap.toMatrixAlgEquiv_apply, Pi.basisFun_repr, Pi.basisFun_apply]

theorem scalarMatrix_apply (x : Fin S.n → B) (j : Fin S.n) :
    (∑ k : Fin S.n, S.scalarMatrix j k * x k) = S.projector x j := by
  let v := Pi.basisFun B (Fin S.n)
  have hv (k : Fin S.n) : v k = Pi.single k 1 := by simp only [v, Pi.basisFun_apply]
  have hx : (∑ k : Fin S.n, x k • v k) = x := by
    simpa only [v, Pi.basisFun_repr] using v.sum_repr x
  calc
    _ = ∑ k : Fin S.n, (x k • S.projector (v k)) j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [S.scalarMatrix_col j k]
      change S.projector (Pi.single k 1) j * x k = x k * S.projector (v k) j
      rw [hv k]
      exact mul_comm _ _
    _ = S.projector (∑ k : Fin S.n, x k • v k) j := by
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul]
    _ = _ := congrArg (fun y : Fin S.n → B => S.projector y j) hx

end NativeActualFibreWindowFreeSectionSplit

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)

def nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit
    (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let I := s.image nativeD5SixChartIndex
    let A := NativeD5OriginalKappaOldWindowRing K I
    let B := NativeD5OriginalKappaFibreWindowRing K c i hi I
    let M := NativeD5OriginalKappaOldWindowUSections K U I
    letI : Algebra A B := nativeD5OriginalKappaWindowAlgebra K c i hi I
    NativeActualFibreWindowFreeSectionSplit B (B ⊗[A] M) := by
  classical
  exact Classical.choice (by
    obtain ⟨n, j, p, h⟩ := nativeD5OriginalKappaSameUFiniteFace_freeSectionRetract K U c i hi pt s hs
    exact ⟨⟨n, j, p, h⟩⟩)

#print axioms NativeActualFibreWindowFreeSectionSplit.scalarMatrix_idempotent
#print axioms NativeActualFibreWindowFreeSectionSplit.scalarMatrix_apply
#print axioms nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit
end HigherReconstruction.D5ActualAffine
end
