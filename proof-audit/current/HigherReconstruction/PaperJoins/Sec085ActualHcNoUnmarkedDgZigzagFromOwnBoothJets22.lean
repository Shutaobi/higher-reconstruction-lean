import HigherReconstruction.PaperJoins.Sec053OriginalRingsFromActualBooth646AndPublishedKeller
import HigherReconstruction.PaperJoins.Sec085ActualUnmarkedOriginalFamilyFibreAnd22JetDistinguishParameter

/-! For two distinct parameters of the actual H_c family, an unmarked
derived contraction-algebra path would reconstruct the actual local
rings, contradicting their computed twenty-two jets.  All reconstruction
inputs are the same actual two Booth sites, not an arbitrary ReadPoint
or an unverified reconstruction implication. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth PointRecovery.Morita PointRecovery.Morita.Hoch

variable {k : Type} [Field k] [CharZero k] {c d : k}
variable {M I : Type} [Fintype I] [DecidableEq I]
  [IsLocalRing (Local.BaseRing c)] [IsNoetherianRing (Local.BaseRing c)] [IsDomain (Local.BaseRing c)]
  [AddCommGroup M] [Module (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M] [Module k M]
  [IsScalarTower k (Local.BaseRing c) M]
variable {N J : Type} [Fintype J] [DecidableEq J]
  [IsLocalRing (Local.BaseRing d)] [IsNoetherianRing (Local.BaseRing d)] [IsDomain (Local.BaseRing d)]
  [AddCommGroup N] [Module (Local.BaseRing d) N] [Module.Finite (Local.BaseRing d) N] [Module k N]
  [IsScalarTower k (Local.BaseRing d) N]
variable {K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k} {m : Morse k}
  {E : Equation k I (Local.BaseRing c)} {E' : Equation k J (Local.BaseRing d)}
universe z
variable {kw : Type} [Field kw] [CharZero kw] {Zf : Type z} [Field Zf] [LinearOrder Zf]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem originalHcNoUnmarkedDerivedZigzagFromActualBoothAndRingReconstruction85
    (A : Order k (Local.BaseRing c) M) (B : Order k (Local.BaseRing d) N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (pa : sa.Nonpositive 3) (pb : sb.Nonpositive 3)
    (oa : Models.Classification E sa.sg sa.Γ)
    (ob : Models.Classification E' sb.sg sb.Γ)
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k)
    (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} k)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} k)
    (μ : Star.Analytic Zf kw) (D : ResidueDual.Node.Chart.Core (k':=kw) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (graph : Graph.COS41.{0,0} kw)
    (dr : (E.split m).normalized.o.isSome = true →
      DRComponentInput kw (E.split m).normalized.residual)
    (hA5 : Motion.Stokes.Configuration.A5 μ (E.orderA5 m) (E.paletteA5 m kw))
    (dr' : DR22 (E.paletteA5 m kw) (E.orderA5 m) (width (E.split m).normalized.residual))
    (ne : c≠d) :
    IsEmpty (Zigzag (full ((C (Local.BaseRing c) M).data k)) (full ((C (Local.BaseRing d) N).data k))) := by
  refine ⟨fun path => ?_⟩
  have iso := (originalRingsFromActualBooth646AndPublishedKeller53 A B sa sb pa pb path oa ob
    Js Jl Ks Kl Ka Kd μ D ch nul graph dr hA5 dr').2.2.2
  exact ne (Jets22.completed_iff.mp iso)

#print axioms originalHcNoUnmarkedDerivedZigzagFromActualBoothAndRingReconstruction85
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
