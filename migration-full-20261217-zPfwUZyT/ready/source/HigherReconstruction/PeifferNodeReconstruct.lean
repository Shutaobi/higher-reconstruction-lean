import HigherReconstruction.PeifferDetermination
import HigherReconstruction.PeifferNodeVanishing

/-! # Any contraction algebra isomorphic to k[[s]] has the zero test
Neither the residue parameter nor a preferred class is required of φ.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open ResidueDual Series FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type u} [Field k] {R S : ℕ → Type u}
  [∀ n, CommRing (R n)] [∀ n, CommRing (S n)]
  [∀ n, Algebra k (R n)] [∀ n, Algebra k (S n)]
  [IsNoetherianRing (R 0)] [IsLocalRing (R 0)]
  [IsNoetherianRing (S 0)] [IsLocalRing (S 0)]
  [IsAdicComplete (IsLocalRing.maximalIdeal (R 0)) (R 0)] [IsAdicComplete (IsLocalRing.maximalIdeal (S 0)) (S 0)]
  [IsDomain (R 0)] [IsDomain (S 0)]
  {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module (R 0) G] [Module (S 0) H]
  [IsScalarTower k (R 0) G] [IsScalarTower k (S 0) H]
  [Module.Finite (R 0) G] [Module.Finite (S 0) H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner (R 0) G)] [IsEmpty (Corner (S 0) H)]

set_option maxHeartbeats 1300000
variable (φ : (C (R 0) G).A k ≃ₐ[k] (C (S 0) H).A k) (B : Locus (R 0) G) (D : Locus (S 0) H)
  (resT : Function.Surjective (algebraMap k ((R 0) ⧸ IsLocalRing.maximalIdeal (R 0))))
  (resU : Function.Surjective (algebraMap k ((S 0) ⧸ IsLocalRing.maximalIdeal (S 0))))
  {s : (balanced ((C (R 0) G).data k)).Choice} {r : (balanced ((C (S 0) H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k B.generator resT).chart
    (Standard.cech k B.generator resT) (pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k D.generator resU).chart
    (Standard.cech k D.generator resU) (pull (actual k) (Kernel.actions r)))

variable (a : Inputs ((C (R 0) G).data k) (R 0)) (b : Inputs ((C (S 0) H).data k) (S 0))
  (roots : Block.RootCondition k) (cos : COS.HasEnvelope a.transfer.M a.transfer.m)

variable {K : Cat.Perfect.{u,v} k} (x : Enhanced K a) (y : Enhanced K b)
  {κ : x.sg.O} {κ' : y.sg.O}
  {ρ : Cat.Rep k (R 0) x.sg.O} {ρ' : Cat.Rep k (S 0) y.sg.O}
  (g : ρ.Geometry x.sg.G κ) (g' : ρ'.Geometry y.sg.G κ')
  {α β : Spine.Split} (two : Cat.DG.SectionTwo R S α β x.sg.B y.sg.B κ κ')
  (d : α.dim = 3) (d' : β.dim = 3)



include p q roots cos g g' two d d' in
theorem reconstruction_series (θ : (C (R 0) G).A k ≃ₐ[k] O k) :
    fullOver ((C (R 0) G).data k) ((C (S 0) H).data k) φ ∧
      Nonempty (Cat.Path x.sg y.sg) ∧ Nonempty (R 0 ≃ₐ[k] S 0) := by

  apply reconstruction φ B D resT resU p q a b roots cos x y g g' two d d' s r
  unfold EqualCyclic
  exact ResidueDual.Node.orbit_curve _ θ _ φ _ _

#print axioms reconstruction_series
end HigherReconstruction.PeifferBar.Adjoined
