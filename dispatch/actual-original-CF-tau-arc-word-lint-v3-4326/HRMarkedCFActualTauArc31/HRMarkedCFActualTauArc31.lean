import HigherReconstruction.HHAngularCFLift

/-! The actual signed CF tensor derivative attached to a literal
ordered arc, including codimension-one parent arcs. On every regular
graph slot it is definitionally the already used original tauOne. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b m : ℕ}

def cfActualTauArc31 (o : Weight.Labels I) (D : Vertex b m → ℤ)
    (a : Arc b m) (r : Option I) : Module.End k (Space k I b m) :=
  Weight.χ k (axisDegree r) •
    (liftAt (bump D a.2 (axisDegree r)) (.inl a.1)
      (1-axisDegree r) (Grid.CFSource.dual o r)).comp
    (liftAt D a.2 (axisDegree r) (Grid.CFSource.coord o r))

def cfActualTauArcAdvance31 (D : Vertex b m → ℤ)
    (a : Arc b m) (r : Option I) : Vertex b m → ℤ :=
  bump (bump D a.2 (axisDegree r)) (.inl a.1) (1-axisDegree r)

omit [CharZero k] in
theorem cfActualTauArc_onSlot31 (o : Weight.Labels I) (G : Graph b m)
    (D : Vertex b m → ℤ) (e : Slot b m) (r : Option I) :
    cfActualTauArc31 (k:=k) o D (G.src e,G.dst e) r = tauOne (k:=k) o G D e r := rfl

omit [Fintype I] [DecidableEq I] in
theorem cfActualTauArcAdvance_onSlot31 (G : Graph b m)
    (D : Vertex b m → ℤ) (e : Slot b m) (r : Option I) :
    cfActualTauArcAdvance31 D (G.src e,G.dst e) r = advance G D e r := rfl

#print axioms cfActualTauArc_onSlot31
#print axioms cfActualTauArcAdvance_onSlot31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
