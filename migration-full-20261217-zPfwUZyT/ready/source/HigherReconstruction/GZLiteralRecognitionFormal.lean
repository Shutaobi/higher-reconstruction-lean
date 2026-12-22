
import HigherReconstruction.GZLiteralRecognition
import HigherReconstruction.GKJet
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open Moser Jacobi
open Moser.AffineZariski Moser.InverseLimit
open scoped Classical
variable {k J K : Type} [Field k] [Fintype J] [Fintype K] [CharZero k]
variable {V : Moser.Series k J} {W : Moser.Series k K}

theorem recognize_literal_formal (S : BouquetModel V) (T : BouquetModel W)
    (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T)
    {ω : K → ℕ} (hw : ∀ a, 0 < ω a)
    (homogeneous : Weights.Homogeneous ω (jac (Jacobi.order K) W))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k) :
    Weights.Right (Chain.potential S.normal) (Chain.potential T.normal) :=
  recognize_literal S T φ hw homogeneous (Weights.formal_criterion ch nul)

#print axioms recognize_literal_formal
end HigherReconstruction.PCDual.GZ.Literal

