import HigherReconstruction.PeifferNodeGraphRecovery
import HigherReconstruction.PeifferNodeFiniteLine

/-! # Recover the node from the algebra alone, conditional on the named external comparisons

Support dimension, the residue field, omitted coordinates, the sections
defining the primary obstruction, and the target split shape are computed
here. The stable duality, NCCR comparisons and two framed enhancement
and Keller comparisons remain separate named inputs. -/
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

def UsesGraph : Prop :=
  ∀ (U : Type u) [CommRing U] [Algebra k U]
    [IsNoetherianRing U] [IsLocalRing U]
    [IsAdicComplete (IsLocalRing.maximalIdeal U) U] [IsDomain U]
    (H : Type u) [AddCommGroup H] [Module k H] [Module U H]
    [IsScalarTower k U H] [Module.Finite U H] [Nontrivial H] [IsEmpty (Corner U H)]
    (θ : (C U H).A k ≃ₐ[k] O k)
    (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J]
    (A : Characteristic.K.HExt.Polar.Split k I J) (_dim : Fintype.card I = 4)
    (e : U ≃ₐ[k] Node.Chart.TargetRing A.potential)
    (_q : ResidueDual.Chart.Duality
      (Standard.source k (lineLocus θ).generator (Node.Chart.target_residue e)).chart
      (Standard.cech k (lineLocus θ).generator (Node.Chart.target_residue e))
      (pull (actual k)
        (PeifferBar.Kernel.actions (PeifferBar.Kernel.chosen (balanced ((C U H).data k))))))
    (a : Comparisons ((C N.R N.G).data k)) (b : OrdinaryNCCR ((C U H).data k) U)
    (_roots : Block.RootCondition k) (_cos : COS.HasEnvelope a.transfer.M a.transfer.m)
    (K : Cat.Perfect.{u,u+1} k) (x : SignGeometry K a) (y : Geometric K b)
    (κ : x.sg.O) (κ' : y.sg.O)
    (ρ : Cat.Rep k N.R x.sg.O) (ρ' : Cat.Rep k U y.sg.O)
    (_g : ρ.Geometry x.sg.G κ) (_g' : ρ'.Geometry y.sg.G κ')
    (_mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast U (U × H) 3)
    (W : Node.Chart.GraphInput.{u,v} A x.sg y.sg κ κ')
    (_cmp : ∀ p : Node.Chart.supportedPath x.sg y.sg κ κ',
      Nonempty (Node.Chart.Walk A x.sg y.sg κ κ' W p)),
    fullOver ((C N.R N.G).data k) ((C U H).data k) (N.computed.even.trans θ.symm) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧
      Nonempty (Cat.Path (x.sg.B.full (x.sg.G.thickOf κ)).world
        (y.sg.B.full (y.sg.G.thickOf κ')).world) ∧
      Node.Chart.SplitProfile A ∧ Nonempty (N.R ≃ₐ[k] U)

theorem usesGraph (chart : Surface k ≃ₐ[k] N.R) (bound : N.DimBound) (ready : Ready ((C N.R N.G).data k)) :
    UsesGraph.{u,v} N := by
  intro U _ _ _ _ _ _ H _ _ _ _ _ _ _ θ I J _ _ _ A dim e q a b roots cos K x y
    κ κ' ρ ρ' g g' mcm W cmp
  let D := lineLocus θ
  have resU := Node.Chart.target_residue e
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
  obtain ⟨probes⟩ := cmp t
  haveI := Cat.finite_prod U U H
  obtain ⟨j,⟨b⟩⟩ := Node.Chart.graph_recovery (C U H) θ mcm roots A dim e
    x.sg y.sg κ κ' W t probes
  exact ⟨z,⟨p⟩,⟨t⟩,j,⟨chart.symm.trans b⟩⟩

#print axioms usesGraph
end HigherReconstruction.ResidueDual.Node.Ground

