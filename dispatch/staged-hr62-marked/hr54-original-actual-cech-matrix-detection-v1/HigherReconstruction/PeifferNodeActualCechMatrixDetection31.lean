import HigherReconstruction.PeifferNodeOriginalCechGeneratorKernelReads31
import HigherReconstruction.PeifferNodeCompletedOriginalMarkedMatrixProbes31

/-! The actual three scalar/line sections detect any pair of local
matrices, hence also overlap-compatible pairs. This is the faithful
test on the existing completed algebraic charts, not a construction
of the Rees scheme or an identification of its global End. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private theorem nodeActualCechMatrixExtOfUnits31 {K : Type*} [Semiring K]
    {m n : Matrix (Fin 2) (Fin 2) K}
    (h0 : literalNodeMarkedMatrixApply31 m (1,0) = literalNodeMarkedMatrixApply31 n (1,0))
    (h1 : literalNodeMarkedMatrixApply31 m (0,1) = literalNodeMarkedMatrixApply31 n (0,1)) : m = n := by
  have h00 : m 0 0 = n 0 0 := by
    simpa only [literalNodeMarkedMatrixApply31, mul_one, mul_zero, add_zero] using
      (congrArg (fun t : K × K => t.1) h0)
  have h10 : m 1 0 = n 1 0 := by
    simpa only [literalNodeMarkedMatrixApply31, mul_one, mul_zero, add_zero] using
      (congrArg (fun t : K × K => t.2) h0)
  have h01 : m 0 1 = n 0 1 := by
    simpa only [literalNodeMarkedMatrixApply31, mul_one, mul_zero, zero_add] using
      (congrArg (fun t : K × K => t.1) h1)
  have h11 : m 1 1 = n 1 1 := by
    simpa only [literalNodeMarkedMatrixApply31, mul_one, mul_zero, zero_add] using
      (congrArg (fun t : K × K => t.2) h1)
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by
    refine Fin.cases (motive := fun j : Fin 2 => j = 0 ∨ j = 1) (Or.inl rfl) ?_ i
    intro j
    exact Or.inr (congrArg Fin.succ (Subsingleton.elim j (0 : Fin 1)))
  apply Matrix.ext
  intro i j
  rcases two i with rfl | rfl
  · rcases two j with rfl | rfl
    · exact h00
    · exact h01
  · rcases two j with rfl | rfl
    · exact h10
    · exact h11

/-- Retain the actual restricted section, not the coordinate used
to describe it. The three callers below use the exact original E0/E1. -/
private abbrev originalNodeDetectionRestricted31 {X : Type*} {x y : X} (_ : x = y) : X := x

variable (k : Type u) [Field k] [NeZero (2 : k)]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

def literalCompletedNodeActualDetectionProbeU31 :
    LiteralNodeKernelGenerator31 → LiteralCompletedNodeU31 k × LiteralCompletedNodeU31 k
  | .one => ((originalNodeDetectionRestricted31
      (literalCompletedNodeActualScalarRestrictionRead31 k (1 : Formal k))).1, 0)
  | .a => (0, (originalNodeDetectionRestricted31
      (literalCompletedNodeActualARestRead31 k (1 : Formal k))).1)
  | .b => (0, (originalNodeDetectionRestricted31
      (literalCompletedNodeActualBRestRead31 k (1 : Formal k))).1)

def literalCompletedNodeActualDetectionProbeW31 :
    LiteralNodeKernelGenerator31 → LiteralCompletedNodeW31 k × LiteralCompletedNodeW31 k
  | .one => ((originalNodeDetectionRestricted31
      (literalCompletedNodeActualScalarRestrictionRead31 k (1 : Formal k))).2, 0)
  | .a => (0, (originalNodeDetectionRestricted31
      (literalCompletedNodeActualARestRead31 k (1 : Formal k))).2)
  | .b => (0, (originalNodeDetectionRestricted31
      (literalCompletedNodeActualBRestRead31 k (1 : Formal k))).2)

theorem literalCompletedNodeActualDetectionUnitsU31 :
    literalCompletedNodeActualDetectionProbeU31 k .one = (1,0) ∧
    literalCompletedNodeActualDetectionProbeU31 k .a = (0,1) := by
  constructor
  · have h := congrArg (fun t : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k => t.1)
      (literalCompletedNodeActualScalarRestrictionRead31 k (1 : Formal k))
    exact Prod.ext (h.trans (Algebra.TensorProduct.one_def).symm) rfl
  · have h := congrArg (fun t : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k => t.1)
      (literalCompletedNodeActualARestRead31 k (1 : Formal k))
    exact Prod.ext rfl (h.trans (Algebra.TensorProduct.one_def).symm)

theorem literalCompletedNodeActualDetectionUnitsW31 :
    literalCompletedNodeActualDetectionProbeW31 k .one = (1,0) ∧
    literalCompletedNodeActualDetectionProbeW31 k .b = (0,1) := by
  constructor
  · have h := congrArg (fun t : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k => t.2)
      (literalCompletedNodeActualScalarRestrictionRead31 k (1 : Formal k))
    exact Prod.ext (h.trans (Algebra.TensorProduct.one_def).symm) rfl
  · have h := congrArg (fun t : LiteralCompletedNodeU31 k × LiteralCompletedNodeW31 k => t.2)
      (literalCompletedNodeActualBRestRead31 k (1 : Formal k))
    exact Prod.ext rfl (h.trans (Algebra.TensorProduct.one_def).symm)

/-- Read the genuine three sections with the same column convention as the
existing marked operators. Equality on these restrictions detects both
local matrices, in particular when they are overlap-compatible. -/
theorem literalCompletedNodeActualCechMatricesExt31
    {U U' : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeU31 k)}
    {W W' : Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeW31 k)}
    (hu : ∀ g, literalNodeMarkedMatrixApply31 U (literalCompletedNodeActualDetectionProbeU31 k g) =
      literalNodeMarkedMatrixApply31 U' (literalCompletedNodeActualDetectionProbeU31 k g))
    (hw : ∀ g, literalNodeMarkedMatrixApply31 W (literalCompletedNodeActualDetectionProbeW31 k g) =
      literalNodeMarkedMatrixApply31 W' (literalCompletedNodeActualDetectionProbeW31 k g)) :
    U = U' ∧ W = W' := by
  obtain ⟨h0u,hau⟩ := literalCompletedNodeActualDetectionUnitsU31 k
  obtain ⟨h0w,hbw⟩ := literalCompletedNodeActualDetectionUnitsW31 k
  refine ⟨nodeActualCechMatrixExtOfUnits31 ?_ ?_, nodeActualCechMatrixExtOfUnits31 ?_ ?_⟩
  · simpa only [h0u] using hu .one
  · simpa only [hau] using hu .a
  · simpa only [h0w] using hw .one
  · simpa only [hbw] using hw .b

#print axioms literalCompletedNodeActualDetectionUnitsU31
#print axioms literalCompletedNodeActualDetectionUnitsW31
#print axioms literalCompletedNodeActualCechMatricesExt31
end HigherReconstruction.ResidueDual.Node.Cech
end
