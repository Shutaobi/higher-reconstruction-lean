import HigherReconstruction.PeifferNodeActualCechCompatibleMatrixRing31

/-! The four original marked matrices are literal members of the two-chart
compatible ring. Scalar pairs use the same original base inclusions. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private theorem nodeCechTwoGaugeMulInv31 {C : Type*} [Semiring C]
    (j t : C) (h : j*t = 1) :
    Matrix.diagonal (fun i : Fin 2 => if i=0 then 1 else j) *
        Matrix.diagonal (fun i : Fin 2 => if i=0 then 1 else t) = 1 := by
  have hdiag : (fun i : Fin 2 => (if i=0 then (1:C) else j) * (if i=0 then 1 else t)) =
      (fun _ : Fin 2 => (1:C)) := by
    funext i
    by_cases hi : i=0
    · simp [hi]
    · simp [hi,h]
  rw [Matrix.diagonal_mul_diagonal, hdiag, Matrix.diagonal_one]

private theorem nodeCechIntertwinesOfConj31 {A : Type*} [Monoid A]
    {x y t j : A} (h : x = t*y*j) (hj : j*t = 1) : x*t = t*y :=
  calc
    x*t = (t*y)*(j*t) := by rw [h,mul_assoc]
    _ = t*y := by rw [hj,mul_one]

private theorem nodeCechScalarDiagonalsIntertwine31 {A B C : Type*}
    [Ring A] [Ring B] [CommRing C] (f : A →+* C) (g : B →+* C)
    (d : Fin 2 → C) (a : A) (b : B) (h : f a = g b) :
    (Matrix.diagonal (fun _ : Fin 2 => a)).map f * Matrix.diagonal d =
      Matrix.diagonal d * (Matrix.diagonal (fun _ : Fin 2 => b)).map g := by
  rw [Matrix.diagonal_map (map_zero f), Matrix.diagonal_map (map_zero g), h]
  exact Matrix.commute_diagonal _ _

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31 literalNodeOriginalConeUAlgebra31
  literalNodeOriginalConeWAlgebra31

theorem literalCompletedNodeCechGaugeLeftInverse31 :
    literalNodeCompletedMarkGauge31 k (-1) * literalNodeCompletedMarkGauge31 k 1 = 1 := by
  have h : literalNodeCompletedMarkFrame31 k (-1) * literalNodeCompletedMarkFrame31 k 1 = 1 := by
    rw [← literalNodeCompletedMarkResJ31 k, ← literalNodeCompletedMarkResT31 k]
    exact (mul_comm _ _).trans (literalCompletedNodeOverlap_reciprocal31 k)
  exact nodeCechTwoGaugeMulInv31 _ _ h

def literalCompletedNodeCechMarkedLift31 (g : LiteralNodeOriginalMark31) :
    ↥(literalCompletedNodeCechCompatibleMatrixRing31 k) :=
  ⟨(literalNodeCompletedMarkU31 k g, literalNodeCompletedMarkW31 k g),
    (literalCompletedNodeCechCompatibleMatrix_mem31 k _).2
      (nodeCechIntertwinesOfConj31 (literalNodeCompletedMarkConj31 k g)
        (literalCompletedNodeCechGaugeLeftInverse31 k))⟩

theorem literalCompletedNodeCechMarkedLift_components31 (g : LiteralNodeOriginalMark31) :
    (literalCompletedNodeCechMarkedLift31 k g).val =
      (literalNodeCompletedMarkU31 k g, literalNodeCompletedMarkW31 k g) := rfl

def literalCompletedNodeCechScalarLift31 (s : Formal k) :
    ↥(literalCompletedNodeCechCompatibleMatrixRing31 k) := by
  let a : LiteralCompletedNodeU31 k := s ⊗ₜ[cone k] (1 : ↥(chartU k))
  let b : LiteralCompletedNodeW31 k := s ⊗ₜ[cone k] (1 : ↥(chartW k))
  refine ⟨(Matrix.diagonal fun _ : Fin 2 => a, Matrix.diagonal fun _ : Fin 2 => b), ?_⟩
  apply (literalCompletedNodeCechCompatibleMatrix_mem31 k _).2
  have h : literalCompletedNodeResU31 k a = literalCompletedNodeResW31 k b := by
    calc
      _ = s ⊗ₜ[cone k] (1 : Laurent k) := literalCompletedNodeResU_tmul31 k s 1
      _ = _ := (literalCompletedNodeResW_tmul31 k s 1).symm
  exact nodeCechScalarDiagonalsIntertwine31
    (literalCompletedNodeResU31 k).toRingHom (literalCompletedNodeResW31 k).toRingHom
    (fun i => if i=0 then 1 else literalNodeCompletedMarkFrame31 k 1) a b h

theorem literalCompletedNodeCechScalarLift_components31 (s : Formal k) :
    (literalCompletedNodeCechScalarLift31 k s).val =
      (Matrix.diagonal fun _ : Fin 2 => s ⊗ₜ[cone k] (1 : ↥(chartU k)),
       Matrix.diagonal fun _ : Fin 2 => s ⊗ₜ[cone k] (1 : ↥(chartW k))) := rfl

#print axioms literalCompletedNodeCechGaugeLeftInverse31
#print axioms literalCompletedNodeCechMarkedLift_components31
#print axioms literalCompletedNodeCechScalarLift_components31
end HigherReconstruction.ResidueDual.Node.Cech
end
