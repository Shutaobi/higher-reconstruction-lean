import HigherReconstruction.PeifferOrdEnhanced
import HigherReconstruction.PeifferNodeRecovery

/-! # Axis recognition with third-syzygy projectivity as sole gldim premise -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Ground
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open PeifferBar.Adjoined FiniteQuotient FiniteQuotient.Standard
universe u v w₁ w₂ w₃ w₄ w₅
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
  ringStages algStages
variable {k : Type u} [Field k] (N : Ground k)

set_option maxHeartbeats 2300000

def UsesSyzygies : Prop :=
  ∀ (rest S : ℕ → Type u) [∀ n, CommRing (rest n)] [∀ n, CommRing (S n)]
    [∀ n, Algebra k (rest n)] [∀ n, Algebra k (S n)]
    [IsNoetherianRing (S 0)] [IsLocalRing (S 0)]
    [IsAdicComplete (IsLocalRing.maximalIdeal (S 0)) (S 0)] [IsDomain (S 0)]
    (H : Type u) [AddCommGroup H] [Module k H] [Module (S 0) H]
    [IsScalarTower k (S 0) H] [Module.Finite (S 0) H] [Nontrivial H] [IsEmpty (Corner (S 0) H)]
    (θ : (C (S 0) H).A k ≃ₐ[k] O k) (D : Locus (S 0) H)
    (resU : Function.Surjective (algebraMap k ((S 0) ⧸ IsLocalRing.maximalIdeal (S 0))))
    (r : (balanced ((C (S 0) H).data k)).Choice)
    (_q : ResidueDual.Chart.Duality (Standard.source k D.generator resU).chart
      (Standard.cech k D.generator resU) (pull (actual k) (PeifferBar.Kernel.actions r)))
    (a : OrdinaryNCCR ((C N.R N.G).data k) N.R) (b : OrdinaryNCCR ((C (S 0) H).data k) (S 0))
    (_roots : Block.RootCondition k) (_cos : COS.HasEnvelope a.transfer.M a.transfer.m)
    (K : Cat.Perfect.{u,v} k) (x : Geometric K a) (y : Geometric K b)
    (κ : x.sg.O) (κ' : y.sg.O)
    (ρ : Cat.Rep k N.R x.sg.O) (ρ' : Cat.Rep k (S 0) y.sg.O)
    (_g : ρ.Geometry x.sg.G κ) (_g' : ρ'.Geometry y.sg.G κ')
    (α β : Spine.Split) (_two : Cat.DG.SectionTwo.{u,v,w₁,w₂,w₃,w₄,w₅} (N.stages rest) S α β x.sg.B y.sg.B κ κ')
    (_d : α.dim = 3) (_d' : β.dim = 3),
    fullOver ((C N.R N.G).data k) ((C (S 0) H).data k) (N.computed.even.trans θ.symm) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧ Nonempty (N.R ≃ₐ[k] S 0)

theorem usesSyzygies : UsesSyzygies.{u,v,w₁,w₂,w₃,w₄,w₅} N := by
  intro rest S _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ θ D resU r q a b roots cos K x y
    κ κ' ρ ρ' g g' α β two d d'
  exact N.recognizes rest S H θ D resU r q a.inputs b.inputs roots cos
    K x.enhanced y.enhanced κ κ' ρ ρ' g g' α β two d d'

#print axioms usesSyzygies
end HigherReconstruction.ResidueDual.Node.Ground

