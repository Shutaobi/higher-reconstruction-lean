import HigherReconstruction.PeifferNodeRightEquation

/-! # Node recovery with no ambient size or composite-route comparison premise -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open PrimeGrowth
open Periodic (Cat)
universe u v
variable {k I U G : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I]
  [CommRing U] [Algebra k U] [IsLocalRing U] [IsNoetherianRing U] [IsDomain U]
  [AddCommGroup G] [Module k G] [Module U G] [IsScalarTower k U G] [Module.Finite U G]
  (c : FiniteQuotient.Corner U G) (θ : c.A k ≃ₐ[k] O k)
  (mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast U G 3)
  (roots : HHPrimitive.Block.RootCondition k)
  (E : Equation k I U) (M : Morse k) (dim : Three U)
  (X Y : Cat.World.{u,u+1} k) (i : X.O) (j : Y.O)
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 4800

include θ mcm roots dim in
theorem read_ledger (L : Ledger.{u,v} (E.split M) X Y i j) (p : supportedPath X Y i j) :
    Fintype.card I = 4 ∧ SplitProfile (E.split M) ∧ E.IsNode := by
  let A := E.split M
  obtain ⟨α,h⟩ := sqrt_neg roots
  obtain ⟨r,v⟩ := graph_count A X Y i j L.D p h (walk A X Y i j L p)
  obtain ⟨f⟩ := A.hyp
  let a := A.normalized
  let e := (E.chart M).trans f
  have fourVars := count_four a e dim r v
  let t := polarTarget a fourVars e
  obtain ⟨m⟩ := four t.layout fourVars r v
  have u := t.marked c θ (target_residue E.coords) mcm m
  have s := split_profile A (profile a fourVars (polar_zero a fourVars e u) r v)
  obtain ⟨b,z,_,_⟩ := u.1
  exact ⟨fourVars,s,E.right_equation M b z s.2.2.2⟩

#print axioms read_ledger
end HigherReconstruction.ResidueDual.Node.Chart.Equation

