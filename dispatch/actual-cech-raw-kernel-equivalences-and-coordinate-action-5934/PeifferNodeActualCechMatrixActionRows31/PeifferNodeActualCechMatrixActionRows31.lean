import HigherReconstruction.PeifferNodeCompletedOriginalMarkedMatrixProbes31
import HigherReconstruction.PeifferNodeCompletedOriginalMarkedMatrices31

/-! A compatible pair of actual matrices preserves the scalar/line
matching equations on the original completed overlap. This narrow
lemma only uses ordinary ring operations on the two displayed rows. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private theorem nodeCechMatchedColumnRows31 {A B K : Type*}
    [Semiring A] [Semiring B] [Semiring K] (f : A →+* K) (g : B →+* K) (t : K)
    (m : Matrix (Fin 2) (Fin 2) A) (n : Matrix (Fin 2) (Fin 2) B)
    (hM : m.map f * Matrix.diagonal (fun i : Fin 2 => if i=0 then 1 else t) =
      Matrix.diagonal (fun i : Fin 2 => if i=0 then 1 else t) * n.map g)
    (x : A × A) (y : B × B) (hx : f x.1 = g y.1) (hy : f x.2 = t * g y.2) :
    f (literalNodeMarkedMatrixApply31 m x).1 = g (literalNodeMarkedMatrixApply31 n y).1 ∧
      f (literalNodeMarkedMatrixApply31 m x).2 = t * g (literalNodeMarkedMatrixApply31 n y).2 := by
  let d : Fin 2 → K := fun i => if i=0 then 1 else t
  have hM' : m.map f * Matrix.diagonal d = Matrix.diagonal d * n.map g := hM
  have hentry (i j : Fin 2) : f (m i j) * d j = d i * g (n i j) := by
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply] using
      congrArg (fun z : Matrix (Fin 2) (Fin 2) K => z i j) hM'
  have hd0 : d 0 = 1 := if_pos rfl
  have hd1 : d 1 = t := if_neg (by decide)
  have h00 : f (m 0 0) = g (n 0 0) := by
    simpa only [hd0,mul_one,one_mul] using hentry 0 0
  have h01 : f (m 0 1) * t = g (n 0 1) := by
    simpa only [hd0,hd1,one_mul] using hentry 0 1
  have h10 : f (m 1 0) = t * g (n 1 0) := by
    simpa only [hd0,hd1,mul_one] using hentry 1 0
  have h11 : f (m 1 1) * t = t * g (n 1 1) := by
    simpa only [hd1] using hentry 1 1
  constructor
  · change f (m 0 0 * x.1 + m 0 1 * x.2) = g (n 0 0 * y.1 + n 0 1 * y.2)
    calc
      _ = f (m 0 0) * g y.1 + (f (m 0 1) * t) * g y.2 := by
        simp only [map_add,map_mul,hx,hy,mul_assoc]
      _ = _ := by simp only [h00,h01,map_add,map_mul]
  · change f (m 1 0 * x.1 + m 1 1 * x.2) = t * g (n 1 0 * y.1 + n 1 1 * y.2)
    calc
      _ = f (m 1 0) * g y.1 + (f (m 1 1) * t) * g y.2 := by
        simp only [map_add,map_mul,hx,hy,mul_assoc]
      _ = _ := by simp only [h10,h11,map_add,map_mul,mul_add,mul_assoc]

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

/-- Multiply in the already used original row convention. If the two
matrices satisfy the literal intertwining square and the two inputs
have the original scalar/positive-line match, the output has that
very same match. No original module instance is reconstructed. -/
theorem literalCompletedNodeCechMatrixActionRowsMatch31
    (m : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeU31 k))
    (n : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeW31 k))
    (hM : m.map (literalCompletedNodeResU31 k) * literalNodeCompletedMarkGauge31 k 1 =
      literalNodeCompletedMarkGauge31 k 1 * n.map (literalCompletedNodeResW31 k))
    (x : LiteralCompletedNodeU31 k × LiteralCompletedNodeU31 k)
    (y : LiteralCompletedNodeW31 k × LiteralCompletedNodeW31 k)
    (hx : literalCompletedNodeResU31 k x.1 = literalCompletedNodeResW31 k y.1)
    (hy : literalCompletedNodeResU31 k x.2 =
      literalNodeCompletedMarkFrame31 k 1 * literalCompletedNodeResW31 k y.2) :
    literalCompletedNodeResU31 k (literalNodeMarkedMatrixApply31 m x).1 =
        literalCompletedNodeResW31 k (literalNodeMarkedMatrixApply31 n y).1 ∧
      literalCompletedNodeResU31 k (literalNodeMarkedMatrixApply31 m x).2 =
        literalNodeCompletedMarkFrame31 k 1 *
          literalCompletedNodeResW31 k (literalNodeMarkedMatrixApply31 n y).2 :=
  nodeCechMatchedColumnRows31 (literalCompletedNodeResU31 k).toRingHom
    (literalCompletedNodeResW31 k).toRingHom (literalNodeCompletedMarkFrame31 k 1)
    m n hM x y hx hy

#print axioms literalCompletedNodeCechMatrixActionRowsMatch31
end HigherReconstruction.ResidueDual.Node.Cech
end
