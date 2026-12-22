import HigherReconstruction.GKCompare
import HigherReconstruction.MoserAlgebraicCorollary

/-! Apply the algebraic formal-point construction, without a complex-flow input. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz cyclic_equiv_from_formal_points)
open scoped Classical
variable {k J K L : Type} [Field k] [CharZero k] [Fintype J] [Fintype K] [Fintype L]

namespace Weights
theorem formal_criterion (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k) :
    JetCriterion k J := by
  intro W V _ _ _ _ eq mem
  exact cyclic_equiv_from_formal_points W V eq mem ch nul
end Weights

namespace Extension
open Weights Ordinary

variable {A : Type} [Ring A] [Algebra k A]

theorem compare_formal (law : KellerYang k)
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (Chain.kernel q))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    {S T : DG k} (p : Model S) (r : Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] A) :
    Nonempty (DG.Zigzag S T) :=
  compare law q hw h (formal_criterion ch nul) p r φ ψ
end Extension

#print axioms Weights.formal_criterion
#print axioms Extension.compare_formal
end HigherReconstruction.PCDual.GZ.Jacobi
