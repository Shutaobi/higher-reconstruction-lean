import HigherReconstruction.GZLiteralRecognitionFormal
import HigherReconstruction.KYFormal

/-! # Two literal completed Ginzburg models on a common homogeneous minimal presentation
Unlike the one-homogeneous-potential corollary, neither input potential is
required homogeneous in its native coordinates. The common algebra carries
the homogeneous kernel; the recognized ordinary path retains its own mark. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open Moser Jacobi Ordinary
open Moser.AffineZariski Moser.InverseLimit
open scoped Classical
variable {k I J L A : Type} [Field k] [CharZero k]
    [Fintype I] [Fintype J] [Fintype L] [Ring A] [Algebra k A]
    {V : Moser.Series k I} {W : Moser.Series k J}
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000

def BouquetModel.h0Literal (S : BouquetModel V) :
    (Coh.algebra (literalDG S.E)).carrier.T ≃ₐ[k] (literalJacobi (q:=bouquet I) V).T :=
  (actualH0 S.E).trans (h0Jacobi V S.E S.reverse_rule)

omit [CharZero k] in
theorem BouquetModel.h0Literal_class (S : BouquetModel V) (a : Coh.Z (literalDG S.E)) :
    S.h0Literal (Coh.classOf (literalDG S.E) a) =
      (literalJacobiRelations (q:=bouquet I) V).mkQ (cycleRead S.E a) := by
  change h0Jacobi V S.E S.reverse_rule (actualH0 S.E (Coh.classOf (literalDG S.E) a)) = _
  rw [actualH0_class,h0Jacobi_mk]

omit [CharZero k] in
theorem BouquetModel.extension (S : BouquetModel V) : Extension.Model (literalDG S.E) :=
  ⟨I,inferInstance,V,S.gammaModel,⟨DG.Zigzag.nil _⟩⟩

theorem literal_common_recognition (q : MinPres k L A) {ω : L → ℕ}
    (pos : ∀ l, 0 < ω l) (hom : Weights.Homogeneous ω (Chain.kernel q))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (S : BouquetModel V) (T : BouquetModel W)
    (α : (literalJacobi (q:=bouquet I) V).T ≃ₐ[k] A)
    (β : (literalJacobi (q:=bouquet J) W).T ≃ₐ[k] A) :
    ∃ (z : DG.Zigzag (literalDG S.E) (literalDG T.E)) (σ : A ≃ₐ[k] A),
      ∀ x, σ (α (S.h0Literal x)) = β (T.h0Literal (Coh.along z x)) :=
  Extension.identifies_algebraic q pos hom ch nul S.extension T.extension
    (S.h0Literal.trans α) (T.h0Literal.trans β)

#print axioms BouquetModel.h0Literal_class
#print axioms BouquetModel.extension
#print axioms literal_common_recognition
end HigherReconstruction.PCDual.GZ.Literal

