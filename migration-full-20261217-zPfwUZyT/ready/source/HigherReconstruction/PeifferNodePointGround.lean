import HigherReconstruction.PeifferNodePointResult

/-! # The prescribed-axis full reconstruction with the point comparison installed

The only functoriality input is on the two framed point categories
over the actual support cut. No residual-family premise remains. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Ground
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open PeifferBar.Adjoined FiniteQuotient FiniteQuotient.Standard
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type u} [Field k] [CharZero k] (N : Ground k)

set_option maxHeartbeats 2300000

def UsesPoint : Prop :=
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
    (target : Node.Chart.Target k U)
    (_mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast U (U × H) 3)
    (_cmp : ∀ p : Node.Chart.supportedPath x.sg y.sg κ κ',
      Nonempty (Node.Chart.Probes target.C x.sg y.sg κ κ' p)),
    fullOver ((C N.R N.G).data k) ((C U H).data k) (N.computed.even.trans θ.symm) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧
      Nonempty (Cat.Path (x.sg.B.full (x.sg.G.thickOf κ)).world
        (y.sg.B.full (y.sg.G.thickOf κ')).world) ∧
      target.Recovered ∧ Nonempty (N.R ≃ₐ[k] U)

theorem usesPoint (chart : Surface k ≃ₐ[k] N.R) (bound : N.DimBound) (ready : Ready ((C N.R N.G).data k)) :
    UsesPoint N := by
  intro U _ _ _ _ _ _ H _ _ _ _ _ _ _ θ D resU r q a b roots cos K x y
    κ κ' ρ ρ' g g' target mcm cmp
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
  have j := target.recover (C U H) θ resU mcm roots x.sg y.sg κ κ' t probes
  obtain ⟨b⟩ := j.2
  exact ⟨z,⟨p⟩,⟨t⟩,j,⟨chart.symm.trans b⟩⟩

#print axioms usesPoint
end HigherReconstruction.ResidueDual.Node.Ground

