import HigherReconstruction.PeifferLiteralFixedSameChoiceTargetGammaCore

/-! Specialize the target readback to the actual, independently chosen
native cochain. No second Corner, fixed-phi map, or fraction occurs here. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open HHBarMap.DGSide Periodic PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 300000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 95000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k U N : Type u} [Field k] [CommRing U] [Algebra k U]
  [IsLocalRing U] [IsNoetherianRing U] [IsDomain U]
  [IsAdicComplete (maximalIdeal U) U]
  [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N] [Module.Finite U N]
  {B : Order k U N} [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}

private abbrev markedTarget := Standard.target k B.locus.generator B.res

def ActualNativeGammaResidualAt (j : B.Unmarked J) (a b c : j.transfer.J)
    (z : Principal k (markedTarget (B:=B)).R) (l r : k) : Prop :=
  letI := B.active
  let W := Corner.data (C U N) k
  let T := j.transfer
  let F := (presentation W).taylorQ T.t
  let t := actualPeifferTaylorChoice j
  let u := T.M.proj (Finsupp.single a 1)
  let v := T.M.proj (Finsupp.single b 1)
  let w := T.M.proj (Finsupp.single c 1)
  NativeGammaResidualClaim W j.read t u v w (F (letter (T.M.m [a,b,c])))
    (fun μ : Omega k (markedTarget (B:=B)).R => Omega.unwrap μ z) l r

theorem actualNativeGammaResidualAt_of (j : B.Unmarked J) (a b c : j.transfer.J)
    (ha : j.transfer.M.g a = -1) (hb : j.transfer.M.g b = -1) (hc : j.transfer.M.g c = -1)
    (z : Principal k (markedTarget (B:=B)).R) (l r : k) (hl : l = r) :
    ActualNativeGammaResidualAt j a b c z l r := by
  letI := B.active
  let W := Corner.data (C U N) k
  let T := j.transfer
  let F := (presentation W).taylorQ T.t
  let t := actualPeifferTaylorChoice j
  let u := T.M.proj (Finsupp.single a 1)
  let v := T.M.proj (Finsupp.single b 1)
  let w := T.M.proj (Finsupp.single c 1)
  exact nativeGammaResidualClaim_of W j.read t u v w (F (letter (T.M.m [a,b,c])))
    (fun μ : Omega k (markedTarget (B:=B)).R => Omega.unwrap μ z) l r hl
    (actual_native_raw_gamma_coefficient j a b c ha hb hc)

#print axioms actualNativeGammaResidualAt_of
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
