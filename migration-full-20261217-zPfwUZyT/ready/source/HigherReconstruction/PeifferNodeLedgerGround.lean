import HigherReconstruction.PeifferNodeLedgerRecovery
import HigherReconstruction.PeifferNodeFiniteLine

/-! # The product of the node and a line: ordinary unmarked recognition

The partner starts as a raw finite-coordinate equation on an actual
threefold domain. Input comparisons are local to the indicated sides
or to a single Keller graph. In particular neither a dimension formula
for the ambient ring, nor a family of center comparisons for arbitrary
paths, nor a target primary obstruction is assumed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Ground
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open PeifferBar.Adjoined FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type u} [Field k] [CharZero k] (N : Ground k)

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4800

def UsesLedger : Prop :=
  ∀ (U : Type u) [CommRing U] [Algebra k U]
    [IsNoetherianRing U] [IsLocalRing U]
    [IsAdicComplete (IsLocalRing.maximalIdeal U) U] [IsDomain U]
    (H : Type u) [AddCommGroup H] [Module k H] [Module U H]
    [IsScalarTower k U H] [Module.Finite U H] [Nontrivial H] [IsEmpty (Corner U H)]
    (θ : (C U H).A k ≃ₐ[k] O k)
    (I : Type u) [Fintype I] [DecidableEq I] (E : Node.Chart.Equation k I U)
    (M : Node.Chart.Morse k) (_dim : PrimeGrowth.Three U)
    (_q : ResidueDual.Chart.Duality
      (Standard.source k (lineLocus θ).generator (Node.Chart.target_residue E.coords)).chart
      (Standard.cech k (lineLocus θ).generator (Node.Chart.target_residue E.coords))
      (pull (actual k)
        (PeifferBar.Kernel.actions (PeifferBar.Kernel.chosen (balanced ((C U H).data k))))))
    (a : Comparisons ((C N.R N.G).data k)) (b : OrdinaryNCCR ((C U H).data k) U)
    (_roots : Block.RootCondition k) (_cos : COS.HasEnvelope a.transfer.M a.transfer.m)
    (K : Cat.Perfect.{u,u+1} k) (x : SignGeometry K a) (y : Geometric K b)
    (ρ : Cat.Rep k N.R x.sg.O) (ρ' : Cat.Rep k U y.sg.O)
    (_g : ρ.Geometry x.sg.G (x.Γ (N.R ⧸ IsLocalRing.maximalIdeal N.R)))
    (_g' : ρ'.Geometry y.sg.G (y.Γ (U ⧸ IsLocalRing.maximalIdeal U)))
    (_mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast U (U × H) 3)
    (_L : Node.Chart.Ledger.{u,v} (E.split M) x.sg y.sg
      (x.Γ (N.R ⧸ IsLocalRing.maximalIdeal N.R)) (y.Γ (U ⧸ IsLocalRing.maximalIdeal U))),
    fullOver ((C N.R N.G).data k) ((C U H).data k) (N.computed.even.trans θ.symm) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧
      Nonempty (Cat.Path (x.sg.B.full (x.sg.G.thickOf (x.Γ (N.R ⧸ IsLocalRing.maximalIdeal N.R)))).world
        (y.sg.B.full (y.sg.G.thickOf (y.Γ (U ⧸ IsLocalRing.maximalIdeal U)))).world) ∧
      Fintype.card I = 4 ∧ Node.Chart.SplitProfile (E.split M) ∧ E.IsNode ∧
      Nonempty (N.R ≃ₐ[k] U)

theorem usesLedger (chart : Surface k ≃ₐ[k] N.R) (bound : N.DimBound) (ready : Ready ((C N.R N.G).data k)) :
    UsesLedger.{u,v} N := by
  intro U _ _ _ _ _ _ H _ _ _ _ _ _ _ θ I _ _ E M dim q a b roots cos K x y
    ρ ρ' g g' mcm L
  let κ := x.Γ (N.R ⧸ IsLocalRing.maximalIdeal N.R)
  let κ' := y.Γ (U ⧸ IsLocalRing.maximalIdeal U)
  let D := lineLocus θ
  have resU := Node.Chart.target_residue E.coords
  let Z := (C U H).data k
  have z := from_sign ((C N.R N.G).data k) Z (N.computed.even.trans θ.symm) N.computed
    (Standard.target k D.generator resU).chart (q.relabel (actual k)).coefficients N.R
    a ready (three Z U (q.relabel (actual k)) b.inputs roots resU) roots N.onto cos
  have path := x.path y bound z
  obtain ⟨p⟩ := path
  haveI : Module.Finite k (N.R ⧸ IsLocalRing.maximalIdeal N.R) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) N.onto
  haveI : Module.Finite k (U ⧸ IsLocalRing.maximalIdeal U) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) resU
  have t := g.restricted (B:=x.sg.B) (B':=y.sg.B) g' p
  haveI := Cat.finite_prod U U H
  obtain ⟨h,j,u⟩ := Node.Chart.Equation.read_ledger (C U H) θ mcm roots E M dim
    x.sg y.sg κ κ' L t
  obtain ⟨b⟩ := E.recognized u
  exact ⟨z,⟨p⟩,⟨t⟩,h,j,u,⟨chart.symm.trans b⟩⟩

#print axioms usesLedger
end HigherReconstruction.ResidueDual.Node.Ground

