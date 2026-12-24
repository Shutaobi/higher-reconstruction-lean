import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesReadResidues
import HigherReconstruction.DiagonalPaintAtlas
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31

/-! At the two existing original Booth sites, obtain both actual local
primitive/whole/pair chart presentations from the one published native
Hochschild Standard. There are no extra chosen presentations cA/cB.
The actual path remains the original full singularity route restricted
using the two original residue supports. This is a supplier reduction
for the existing same-site result, not a second generic reconstruction. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry ResidueDual.Node.Chart OneCurve.Four IsLocalRing
open Characteristic.K.HExt.Polar PointRecovery.Morita
open PointRecovery.Morita.Hoch

variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {R' N J : Type} [Fintype J] [DecidableEq J]
    [CommRing R'] [Algebra k R'] [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    {K : Cat.Perfect.{0,1} k} {m : Morse k} {E : Equation k I R} {E' : Equation k J R'}

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem originalTwoBoothSitesReadResiduesFromOnePublishedKeller53
    (A : Order k R M) (B : Order k R' N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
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
    (roots : Block.RootCondition k) (route : Cat.Path sa.sg sb.sg) :
    Nonempty (Cat.Path (Cat.closedWorld sa.sg (sa.Γ (R ⧸ maximalIdeal R)))
      (Cat.closedWorld sb.sg (sb.Γ (R' ⧸ maximalIdeal R')))) ∧ E.ReadPoint E' m := by
  let L : Hoch.Uniform.{0,0} k :=
    (actualWalkStandardFromPublished31.{0,0} Js Jl Ks Kl Ka Kd).uniform
  exact originalTwoBoothSitesReadResidues53 A B sa sb oa ob
    ((E.split m).normalized.chart.rawOf L).presentation
    ((E'.split m).normalized.chart.rawOf L).presentation roots route

#print axioms originalTwoBoothSitesReadResiduesFromOnePublishedKeller53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
