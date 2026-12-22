import HigherReconstruction.PeifferMarkedFullBKSOriginalSameUnitRelabel31
import HigherReconstruction.PeifferMarkedFullUnmarkedBKSCocycle31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSFixedPhiPaired31

/-! Feed the actual full cubics to the original paired native-fraction
reader without changing the comparison map, epsilon, correction or denominators. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R U M N : Type u} [Field k] [CommRing R] [CommRing U]
  [Algebra k R] [Algebra k U] [IsLocalRing R] [IsLocalRing U]
  [IsNoetherianRing R] [IsNoetherianRing U] [IsDomain R] [IsDomain U]
  [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal U) U]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module U N]
  [Module k M] [Module k N] [IsScalarTower k R M] [IsScalarTower k U N]
  [Module.Finite R M] [Module.Finite U N]
variable {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}
variable {B : Order k U N} [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}

local notation "A₁" => Corner.A (C R M) k
local notation "A₂" => Corner.A (C U N) k

def literalFullCubic_sameChoicePairedD2_31
    (i : A.Unmarked G) (j : B.Unmarked J) (φ : A₁ ≃ₐ[k] A₂)
    (hφ : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.corresponds i j φ) :=
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  let L := P.chart.intrinsic Q.chart φ
  let s := actualPeifferTaylorChoice i
  let t := actualPeifferTaylorChoice j
  let denom := literalFixedNextDenom A φ
  let z₁ (n : ℕ) (x : A₁) :=
    literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
  let z₂ (n : ℕ) (x : A₁) :=
    literalE B denom (literalFixedNextRadical A B φ) (literalOrdinaryFraction B denom n (φ x))
  let raw₁ : P.chart.actions.cycles := (i.read.coefficient s).cycle s
  let raw₂ : Q.chart.actions.cycles := (j.read.coefficient t).cycle t
  let h := L.literalFullCubic_sameUnitEquation_relabel31 raw₁ raw₂
    (literalFullCubicCocycle_eq31 i) (literalFullCubicCocycle_eq31 j)
    (literalActualBKS_sameChoiceD2_sameUnit31 i j φ hφ)
  L.literalBKS_sameUnitPairedRead31 raw₁ (literalFullCubicCocycle31 i)
    raw₂ (literalFullCubicCocycle31 j) h z₁ z₂ (fun n x => literalFixedActualFraction A B φ n x)

#print axioms literalFullCubic_sameChoicePairedD2_31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
