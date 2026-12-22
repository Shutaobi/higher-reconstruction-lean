import HigherReconstruction.PeifferKoszulGround
import HigherReconstruction.PeifferNodeResidualMatch

/-! # Fixed-axis reconstruction by the actual point-supported path
No stabilized family, full contact action or inverse-limit axiom is needed here.
The remaining §2 input gives the residual count and finite-order comparisons
only on the closed-point dg subcategories produced by restriction. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Ground
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open PeifferBar.Adjoined FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type u} [Field k] (N : Ground k)

set_option maxHeartbeats 2300000

def UsesJets : Prop :=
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
    (K : Cat.Perfect.{u,v} k) (x : SignGeometry K a) (y : Geometric K b)
    (κ : x.sg.O) (κ' : y.sg.O)
    (ρ : Cat.Rep k N.R x.sg.O) (ρ' : Cat.Rep k U y.sg.O)
    (_g : ρ.Geometry x.sg.G κ) (_g' : ρ'.Geometry y.sg.G κ')
    (target : Residual.Partner k U)
    (_cmp : Cat.Path (x.sg.B.full (x.sg.G.thickOf κ)).world
      (y.sg.B.full (y.sg.G.thickOf κ')).world → target.Compared),
    fullOver ((C N.R N.G).data k) ((C U H).data k) (N.computed.even.trans θ.symm) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧
      Nonempty (Cat.Path (x.sg.B.full (x.sg.G.thickOf κ)).world
        (y.sg.B.full (y.sg.G.thickOf κ')).world) ∧
      target.β = Residual.split ∧ (∃ e, target.h e = 0) ∧ Nonempty (N.R ≃ₐ[k] U)

theorem usesJets (chart : Surface k ≃ₐ[k] N.R) (bound : N.DimBound) (ready : Ready ((C N.R N.G).data k)) :
    UsesJets.{u,v} N := by
  intro U _ _ _ _ _ _ H _ _ _ _ _ _ _ θ D resU r q a b roots cos K x y
    κ κ' ρ ρ' g g' target cmp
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
  have j := cmp t
  obtain ⟨m,⟨e,h,_⟩,_⟩ := target.match_result j
  exact ⟨z,⟨p⟩,⟨t⟩,m,⟨e,h⟩,target.recovery chart j⟩

#print axioms usesJets
end HigherReconstruction.ResidueDual.Node.Ground

