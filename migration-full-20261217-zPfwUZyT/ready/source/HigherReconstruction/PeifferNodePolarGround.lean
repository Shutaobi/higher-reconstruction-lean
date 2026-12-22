import HigherReconstruction.PeifferNodePointGround
import HigherReconstruction.PeifferNodePolarShape

/-! # Recover the node from the target's original split potential

Same enhancement, cohomological, and support data as UsesPoint.
The polar form has arbitrary pair count, square parity, residual count,
and cubic residual series. All four are determined by the theorem. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Ground
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open PeifferBar.Adjoined FiniteQuotient FiniteQuotient.Standard
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type u} [Field k] [CharZero k] (N : Ground k)

set_option maxHeartbeats 2300000

def UsesPolar : Prop :=
  ∀ (U : Type u) [CommRing U] [Algebra k U]
    [IsNoetherianRing U] [IsLocalRing U]
    [IsAdicComplete (IsLocalRing.maximalIdeal U) U] [IsDomain U]
    (H : Type u) [AddCommGroup H] [Module k H] [Module U H]
    [IsScalarTower k U H] [Module.Finite U H] [Nontrivial H] [IsEmpty (Corner U H)]
    (θ : (C U H).A k ≃ₐ[k] O k) (D : Locus U H)
    (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
    (r : (balanced ((C U H).data k)).Choice)
    (_q : ResidueDual.Chart.Duality (Standard.source k D.generator resU).chart
      (Standard.cech k D.generator resU) (pull (actual k) (PeifferBar.Kernel.actions r)))
    (a : Comparisons ((C N.R N.G).data k)) (b : OrdinaryNCCR ((C U H).data k) U)
    (_roots : Block.RootCondition k) (_cos : COS.HasEnvelope a.transfer.M a.transfer.m)
    (K : Cat.Perfect.{u,u+1} k) (x : SignGeometry K a) (y : Geometric K b)
    (κ : x.sg.O) (κ' : y.sg.O)
    (ρ : Cat.Rep k N.R x.sg.O) (ρ' : Cat.Rep k U y.sg.O)
    (_g : ρ.Geometry x.sg.G κ) (_g' : ρ'.Geometry y.sg.G κ')
    (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J]
    (A : Characteristic.K.HExt.Polar.Data k I J) (_dim : Fintype.card I = 4)
    (_present : U ≃ₐ[k] Node.Chart.TargetRing A.potential)
    (_mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast U (U × H) 3)
    (_cmp : ∀ p : Node.Chart.supportedPath x.sg y.sg κ κ',
      Nonempty (Node.Chart.Probes A.chart x.sg y.sg κ κ' p)),
    fullOver ((C N.R N.G).data k) ((C U H).data k) (N.computed.even.trans θ.symm) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧
      Nonempty (Cat.Path (x.sg.B.full (x.sg.G.thickOf κ)).world
        (y.sg.B.full (y.sg.G.thickOf κ')).world) ∧
      Node.Chart.Profile A ∧ Nonempty (N.R ≃ₐ[k] U)

theorem usesPolar (h : UsesPoint N) : UsesPolar N := by
  intro U _ _ _ _ _ _ H _ _ _ _ _ _ _ θ D resU r q a b roots cos K x y
    κ κ' ρ ρ' g g' I J _ _ _ A dim present mcm cmp
  obtain ⟨z,p,⟨t⟩,recovered,base⟩ := h U H θ D resU r q a b roots cos K x y κ κ' ρ ρ' g g'
    (Node.Chart.polarTarget A dim present) mcm cmp
  obtain ⟨m⟩ := cmp t
  obtain ⟨α,e⟩ := Node.Chart.sqrt_neg roots
  obtain ⟨r',v⟩ := Node.Chart.read_count A.chart A.blocks A.normal A.layout x.sg y.sg κ κ' e t m
  have u := Node.Chart.polar_zero A dim present recovered
  exact ⟨z,p,⟨t⟩,Node.Chart.profile A dim u r' v,base⟩

#print axioms usesPolar
end HigherReconstruction.ResidueDual.Node.Ground

