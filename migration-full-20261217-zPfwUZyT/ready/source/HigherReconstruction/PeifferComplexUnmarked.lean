import HigherReconstruction.PeifferComplexTransport
import HigherReconstruction.PeifferContactRead
/-! # No prescribed mark: actual singularity-category path to contact -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic ContactDescent.Small
open ContactDescent.Small.Bridge Moser.AffineZariski
universe u v w z
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [IsDomain R] [IsDomain S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    {K : Type v} [Field K] [CharZero K]
    (A : Type w) (B : Type z) [Field A] [Field B]
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 6500

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  {X Y : Cat.World.{u,u+1} k} {i : X.O} {j : Y.O}
  {ρ : Cat.Rep k R X.O} {σ : Cat.Rep k S Y.O}
  {P : PointRecovery.Morita.Hoch.Panels.{u,u,u+1} k}
  (x : Cat.SplitFrame P (E.split M) X i)
  (y : Cat.SplitFrame P (F.split M) Y j)
  (g : ρ.Geometry X.G i) (g' : σ.Geometry Y.G j)
  (roots : HHPrimitive.Block.RootCondition k)


include x y g g' roots in
theorem analytic_full (ext : Universal k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (real₀ : AnalyticRealization (K:=K) ((E.split M).normalized.residual) A)
    (real₁ : AnalyticRealization (K:=K) ((F.split M).normalized.residual) B)
    (cert : Analytic (K:=K) ((E.split M).normalized.residual) ((F.split M).normalized.residual) A B)
    (p : Cat.Path X Y)
    (d : Three R) (d' : Three S) :
    Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) ∧
    Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M) ∧
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) := by
  obtain ⟨z,read⟩ := E.read_full F M x y g g' roots p
  exact ⟨z,E.analytic_finish F M A B ext ch nul ex step cmp real₀ real₁ cert read roots d d'⟩

#print axioms analytic_full
end HigherReconstruction.ResidueDual.Node.Chart.Equation

