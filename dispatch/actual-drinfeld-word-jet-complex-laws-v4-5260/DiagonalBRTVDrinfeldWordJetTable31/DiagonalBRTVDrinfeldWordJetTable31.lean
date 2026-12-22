import HigherReconstruction.DiagonalBRTVDrinfeldWordJetLaws31

/-! Actual dg target for the separating action. No existence of a dg
table on the raw words and no injectivity of their evaluation is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
open ExactDrinfeldFreeModel31 (LiteralWordLinear31)
open DiagonalWeights (twist)
open DiagonalTower (Cochain Chain)
universe u w
variable {k : Type u} [Field k]

def jetTargetTable31 {X : Type w} (U : X → ℤ → LiteralWordLinear31 k) :
    Table.{u,u+1,w} k X where
  hom A B := jetHomComplex31 (U A) (U B)
  id A := jetHomId31 (U A)
  m := jetHomComp31
  closed _ := rfl
  unit x := ⟨jetHomComp_idLeft31 x,jetHomComp_idRight31 x⟩
  assoc e h f g z := jetHomComp_assoc31 e h f g z
  leibniz e f g := jetHomComp_leibniz31 e f g

#print axioms jetTargetTable31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
end
