import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawDegreeTag21
import HigherReconstruction.BarVariation

/-! Computing the degree-tagged map on the whole actual raw homogeneous
submodule. This uses only finite support of the original free-word
coefficients; it is before any assertion of a grading on the relative quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeRawDegreeTag_homogeneous21 {n : ℤ}
    {x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (hx : x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n) :
    relativeRawDegreeTag21 S K x =
      AddMonoidAlgebra.single n (relativeNormalBlockMk21 S K x) := by
  let e := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  let A : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K] RelativeNormalDegreeCoeffs21 S K :=
    (relativeRawDegreeTag21 S K).toLinearMap
  let B : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K] RelativeNormalDegreeCoeffs21 S K :=
    (AddMonoidAlgebra.lsingle n : RelativeNormalBlockAlgebra21 S K →ₗ[K] RelativeNormalDegreeCoeffs21 S K).comp
      (relativeNormalBlockMk21 S K).toLinearMap
  let F : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K] RelativeNormalDegreeCoeffs21 S K :=
    { toFun := fun v => A v - B v
      map_add' u v := by
        rw [A.map_add,B.map_add]
        abel
      map_smul' a v := by
        exact (by rw [map_smul,map_smul,smul_sub] :
          A (a • v) - B (a • v) = a • (A v - B v)) }
  let G : Words K (NonemptyBlock21 (relativeRawDegreeIndex21 S)) →ₗ[K] RelativeNormalDegreeCoeffs21 S K :=
    F.comp e.symm.toLinearEquiv.toLinearMap
  have f_read (v : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
      F v = relativeRawDegreeTag21 S K v - AddMonoidAlgebra.single n (relativeNormalBlockMk21 S K v) :=
    rfl
  have g_read (v : Words K (NonemptyBlock21 (relativeRawDegreeIndex21 S))) : G v = F (e.symm v) :=
    rfl
  have e_read (w : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
      e.symm (word w) = rawCobBlockWord21 K w := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (rawCobWordCoordinates_word21 (k:=K) w).symm
  have hword (w : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hw : rawCobBlockWeight21 w = n) :
      G (word w) = 0 := by
    rw [g_read,e_read,f_read,relativeRawDegreeTag_word21,hw,sub_self]
  have hs : e x ∈ BarTriangular.Supported K
      (fun w : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)) => rawCobBlockWeight21 w = n) := hx
  have hz : G (e x) = 0 :=
    BarVariation.linear_kill (k:=K) (A:=NonemptyBlock21 (relativeRawDegreeIndex21 S))
      (M:=RelativeNormalDegreeCoeffs21 S K)
      (P:=fun w : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)) => rawCobBlockWeight21 w = n)
      (x:= e x) G hword hs
  rw [g_read,AlgEquiv.symm_apply_apply,f_read] at hz
  exact sub_eq_zero.mp hz

#print axioms relativeRawDegreeTag_homogeneous21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
