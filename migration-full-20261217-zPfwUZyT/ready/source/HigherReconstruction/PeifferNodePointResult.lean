import HigherReconstruction.PeifferNodeAxisEquation
import HigherReconstruction.PeifferNodeCount

/-! # From a supported dg comparison to the actual node equation

The only target coordinate data are the four named ambient directions,
the general split form and its presentation. In particular there is no
chosen number of residual coordinates and no postulated residual contact.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.Axis
open Periodic (Cat)
open IsLocalRing
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4500

open Polynomial in
theorem sqrt_neg {k : Type u} [Field k] (roots : HHPrimitive.Block.RootCondition k) :
    ∃ α : k, α*α = -1 := by
  let p : k[X] := X * X + 1
  have a : p.natDegree ≠ 0 := by
    intro hp
    have t := eq_C_of_natDegree_eq_zero hp
    have y : eval 0 p = eval 1 p := by rw [t,eval_C,eval_C]
    simp [p] at y
  obtain ⟨α,h⟩ := roots p a
  exact ⟨α,eq_neg_of_add_eq_zero_left (by simpa [p,IsRoot] using h)⟩

structure Target (k S : Type u) [Field k] [CharZero k] [CommRing S] [Algebra k S] where
  I : Type u
  [fin : Fintype I]
  [dec : DecidableEq I]
  dim : Fintype.card I = 4
  T : Finset I
  b : I → MvPowerSeries I k
  C : MatrixBar.FirstJet.Chart T b
  J : Type u
  [pairs : Fintype J]
  y : J → I
  z : J → I
  o : Option I
  B : Hyper.Blocks T b y z
  normal : PointRecovery.Corner.Normal o y z b
  layout : Characteristic.K.Axis.Residual.Layout B o
  present : S ≃ₐ[k] TargetRing C.F

attribute [instance] Target.fin Target.dec Target.pairs
namespace Target
variable {k S G : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S] (t : Target k S)

def Recovered : Prop :=
  (∃ m : Marking t.b, m.body = 0 ∧ m.residual = 0 ∧
    t.C.F = MvPowerSeries.X (m.e (Chart.y k)) * MvPowerSeries.X (m.e (Chart.z k)) +
      MvPowerSeries.X (m.e (sq k)) * MvPowerSeries.X (m.e (sq k))) ∧
      Nonempty (Surface k ≃ₐ[k] S)

variable [IsLocalRing S] [IsNoetherianRing S]
    [AddCommGroup G] [Module k G] [Module S G] [IsScalarTower k S G] [Module.Finite S G]
    (c : FiniteQuotient.Corner S G) (θ : c.A k ≃ₐ[k] O k)
    (res : Function.Surjective (algebraMap k (S ⧸ maximalIdeal S)))
    (mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast S G 3)
include θ res mcm

theorem marked (m : Marking t.b) : t.Recovered := by
  let a := t.present.trans (m.chart t.C.hb).symm
  have u := Sing.residual_support a c mcm θ res
  have w : m.residual = 0 := by rw [← m.named,u,map_zero,map_zero]
  have f := m.four_sum t.C.hb
  rw [w,add_zero] at f
  exact ⟨⟨m,u,w,f⟩,⟨(Residual.align (Residual.suffices_zero u)).trans a.symm⟩⟩

theorem recover (roots : HHPrimitive.Block.RootCondition k)
    (X Y : Cat.World.{u,u+1} k) (i : X.O) (j : Y.O)
    (p : supportedPath X Y i j) (m : Probes t.C X Y i j p) : t.Recovered := by
  obtain ⟨α,h⟩ := sqrt_neg roots
  obtain ⟨r,v⟩ := read_count t.C t.B t.normal t.layout X Y i j h p m
  obtain ⟨a⟩ := four t.layout t.dim r v
  exact t.marked c θ res mcm a

#print axioms sqrt_neg
#print axioms marked
#print axioms recover
end Target
end HigherReconstruction.ResidueDual.Node.Chart

