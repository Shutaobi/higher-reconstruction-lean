import HigherReconstruction.DiagonalBRTVLiteralClosedTreeRootCoefficient21
import HigherReconstruction.DiagonalBRTVLiteralClosedTreeReadOfSupport21

/-! The two actual finite signed matrix trees, one on each original chart,
use a single countable coefficient field. Combine their supported rows and
the two potentials before making the coefficient choice. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Finite I] [Finite J]
  {F : MvPowerSeries I k} {F' : MvPowerSeries J k}
  {K Z : Label F} {K' Z' : Label F'}

theorem literalClosedTrees_pairCommonCountableRead21
    (t : LiteralFiniteClosedMatrixTree21 (algebraMap k (MvPowerSeries I k)) K Z)
    (t' : LiteralFiniteClosedMatrixTree21 (algebraMap k (MvPowerSeries J k)) K' Z')
    (Lpre : Subfield k) [Countable Lpre] :
    ∃ L : Subfield k, Countable L ∧ Lpre ≤ L ∧
      (∃ (f : LiteralTreeLiftedPotential21 F L)
        (dK : LiteralTreeCoefficientFactor21 K.down L f)
        (dZ : LiteralTreeCoefficientFactor21 Z.down L f)
        (t₀ : LiteralFiniteClosedMatrixTree21 (algebraMap L (MvPowerSeries I L))
          (literalTreeChosenFactorLabel21 dK) (literalTreeChosenFactorLabel21 dZ)),
        LiteralClosedTreeCoefficientRead21 dK dZ t t₀) ∧
      (∃ (f' : LiteralTreeLiftedPotential21 F' L)
        (dK' : LiteralTreeCoefficientFactor21 K'.down L f')
        (dZ' : LiteralTreeCoefficientFactor21 Z'.down L f')
        (t₀' : LiteralFiniteClosedMatrixTree21 (algebraMap L (MvPowerSeries J L))
          (literalTreeChosenFactorLabel21 dK') (literalTreeChosenFactorLabel21 dZ')),
        LiteralClosedTreeCoefficientRead21 dK' dZ' t' t₀') := by
  have old : Cover (fun L : Subfield k => ∀ a : Lpre, (a : k) ∈ L) :=
    Cover.all (P:=fun (a : Lpre) (L : Subfield k) => (a : k) ∈ L) (fun a => Cover.value (a : k))
  have left := (Cover.series F).both (literalClosedTree_coefficientCover21 t)
  have right := (Cover.series F').both (literalClosedTree_coefficientCover21 t')
  obtain ⟨L,hL,⟨⟨⟨⟨f,hf⟩,ht⟩,⟨⟨f',hf'⟩,ht'⟩⟩,hOld⟩⟩ :=
    ((left.both right).both old).get
  have le : Lpre ≤ L := by
    intro a ha
    exact hOld ⟨a,ha⟩
  let a : LiteralTreeLiftedPotential21 F L := ⟨f,hf⟩
  let b : LiteralTreeLiftedPotential21 F' L := ⟨f',hf'⟩
  obtain ⟨dK⟩ := literalClosedTreeCoefficientSupport_rootFactor21 ht a
  obtain ⟨dK'⟩ := literalClosedTreeCoefficientSupport_rootFactor21 ht' b
  obtain ⟨dZ,t₀,hr⟩ := literalClosedTreeCoefficientRead_of_support21 dK ht
  obtain ⟨dZ',t₀',hr'⟩ := literalClosedTreeCoefficientRead_of_support21 dK' ht'
  exact ⟨L,hL,le,⟨a,dK,dZ,t₀,hr⟩,⟨b,dK',dZ',t₀',hr'⟩⟩

#print axioms literalClosedTrees_pairCommonCountableRead21
end HigherReconstruction.PointRecovery.Morita.Z2
end
