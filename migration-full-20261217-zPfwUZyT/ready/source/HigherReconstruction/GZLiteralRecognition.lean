
import HigherReconstruction.GZLiteralCoh
import HigherReconstruction.GWRecognition
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary Moser Jacobi
open scoped Classical
universe u
variable {k J : Type u} [Field k] [Fintype J]

structure BouquetModel (W : Moser.Series k J) where
  E : CoefficientDifferential (k:=k) (gamma (bouquet J))
  normal : Normal (bouquet J) W
  reverse_rule : ∀ a p, E.d (single (q:=bouquet J) PUnit.unit [reverse a]) p = gradient (bouquet J) W a p
  time_rule : ∀ i p, E.d (single (q:=bouquet J) i [time i]) p = bracket (bouquet J) k Finset.univ i p

namespace BouquetModel
variable {W : Moser.Series k J} (M : BouquetModel W)

def gammaModel : Gamma (bouquet J) W :=
  asGamma M.E W M.normal M.reverse_rule M.time_rule

def oldJacobi : (hZeroAlgebra M.E).T ≃ₐ[k] JacRing W :=
  (actualH0 M.E).symm.trans (h0 M.gammaModel)

def literalToOld : (literalJacobi (q:=bouquet J) W).T ≃ₐ[k] JacRing W :=
  (h0Jacobi W M.E M.reverse_rule).symm.trans M.oldJacobi

def readFormal (x : ZeroArray k (gamma (bouquet J))) : Free k J :=
  ⟨series k J (extendLinear 0 x),series_valid _⟩

theorem oldJacobi_class (x : ZeroArray k (gamma (bouquet J))) :
    M.oldJacobi ((boundariesZero M.E).mkQ x) = πFree W (readFormal x) := by
  have h := actualH0_class M.E (asCycle M.E x)
  rw [asCycle_read] at h
  rw [← h]
  change h0 M.gammaModel ((actualH0 M.E).symm (actualH0 M.E (Coh.classOf (literalDG M.E)
    (asCycle M.E x)))) = _
  rw [AlgEquiv.symm_apply_apply]
  change h0 M.gammaModel (Coh.classOf M.gammaModel.dg (asCycle M.E x)) = _
  exact h0_value M.gammaModel (asCycle M.E x)

theorem literalToOld_class (x : ZeroArray k (gamma (bouquet J))) :
    M.literalToOld ((literalJacobiRelations (q:=bouquet J) W).mkQ x) = πFree W (readFormal x) := by
  change M.oldJacobi ((h0Jacobi W M.E M.reverse_rule).symm ((literalJacobiRelations W).mkQ x)) = _
  rw [← h0Jacobi_mk W M.E M.reverse_rule,AlgEquiv.symm_apply_apply,M.oldJacobi_class]

end BouquetModel

variable {K : Type u} [Fintype K] {V : Moser.Series k J} {W : Moser.Series k K}

theorem lift_literal (S : BouquetModel V) (T : BouquetModel W)
    (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T) :
    ∃ F : Free k J ≃ₐ[k] Free k K,
      (∀ x : ZeroArray k (gamma (bouquet J)),
        πFree W (F (BouquetModel.readFormal x)) =
          T.literalToOld (φ ((literalJacobiRelations V).mkQ x))) ∧
      (∀ n x, Van n (F x) ↔ Van n x) ∧
      Normal (bouquet K) (asFormal (F (Chain.potential S.normal))).val ∧
      jac (Jacobi.order K) (asFormal (F (Chain.potential S.normal))).val = jac (Jacobi.order K) W := by
  let ψ := S.literalToOld.symm.trans (φ.trans T.literalToOld)
  obtain ⟨F,hF,hv,hn,he⟩ := Chain.transformed S.normal ψ (jacPres T.normal)
  refine ⟨F,?_,hv,hn,?_⟩
  · intro x
    change (jacPres T.normal).ρ (F (BouquetModel.readFormal x)) = _
    rw [hF,← S.literalToOld_class]
    change T.literalToOld (φ (S.literalToOld.symm (S.literalToOld ((literalJacobiRelations V).mkQ x)))) = _
    rw [AlgEquiv.symm_apply_apply]
  · rw [he,← Chain.inSeries_J,Chain.kernel]
    apply congrArg Chain.inSeries
    ext x
    exact jac_ker x

#print axioms lift_literal

variable [CharZero k]

theorem recognize_literal (S : BouquetModel V) (T : BouquetModel W)
    (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T)
    {ω : K → ℕ} (hw : ∀ a, 0 < ω a)
    (homogeneous : Weights.Homogeneous ω (jac (Jacobi.order K) W))
    (criterion : Weights.JetCriterion k K) :
    Weights.Right (Chain.potential S.normal) (Chain.potential T.normal) :=
  Weights.quotient_recognition S.normal T.normal (S.literalToOld.symm.trans (φ.trans T.literalToOld))
    hw homogeneous criterion

#print axioms BouquetModel.literalToOld_class
#print axioms recognize_literal
end HigherReconstruction.PCDual.GZ.Literal

