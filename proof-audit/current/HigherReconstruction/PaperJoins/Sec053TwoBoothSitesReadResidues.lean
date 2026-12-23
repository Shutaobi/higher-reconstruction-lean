import HigherReconstruction.PaperJoins.Sec053FixedPhiTwoActualModuleResiduesAndSupport
import HigherReconstruction.MZSelected

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar
variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {R' N J : Type} [Fintype J] [DecidableEq J]
    [CommRing R'] [Algebra k R'] [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    {K : Cat.Perfect.{0,1} k} {m : Morse k} {E : Equation k I R} {E' : Equation k J R'}
set_option maxRecDepth 8500 in
set_option maxHeartbeats 1450000 in
/-- A full route need not send the residue field to the residue field. Restrict to finite End on the actual models. -/
theorem originalTwoBoothSitesReadResidues53
    (A : Order k R M) (B : Order k R' N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (oa : Models.Classification E sa.sg sa.Γ)
    (ob : Models.Classification E' sb.sg sb.Γ)
    {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
    (cA : (E.split m).normalized.chart.Presentation P)
    (cB : (E'.split m).normalized.chart.Presentation P)
    (roots : Block.RootCondition k) (route : Cat.Path sa.sg sb.sg) :
    Nonempty (Cat.Path (Cat.closedWorld sa.sg (sa.Γ (R ⧸ maximalIdeal R)))
      (Cat.closedWorld sb.sg (sb.Γ (R' ⧸ maximalIdeal R')))) ∧ E.ReadPoint E' m := by
  let stA : sa.original.rep.StableEnd sa.sg.G := sa.original.stable sa.image
  let stB : sb.original.rep.StableEnd sb.sg.G := sb.original.stable sb.image
  let ordA : sa.original.rep.Takahashi sa.sg.G :=
    sa.original.assigned_order (Models.order_of_cm E sa.sg sa.Γ A.base_depth oa)
  let ordB : sb.original.rep.Takahashi sb.sg.G :=
    sb.original.assigned_order (Models.order_of_cm E' sb.sg sb.Γ B.base_depth ob)
  have nfA := sa.original.originalMarkedResidueSupport53 m sa.normalization sa.original.rep stA ordA
  have nfB := sb.original.originalMarkedResidueSupport53 m sb.normalization sb.original.rep stB ordB
  exact E.read_full_of_same_support53 E' m
    (sa.original.originalSplitFrameAtResidue53 m sa.normalization cA)
    (sb.original.originalSplitFrameAtResidue53 m sb.normalization cB)
    stA ordA nfA stB ordB nfB roots route

#print axioms originalTwoBoothSitesReadResidues53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
