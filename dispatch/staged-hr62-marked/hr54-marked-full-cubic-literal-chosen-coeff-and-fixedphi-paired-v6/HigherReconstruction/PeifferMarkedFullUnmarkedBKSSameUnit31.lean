import HigherReconstruction.PeifferMarkedFullBKSOriginalSameUnitRelabel31
import HigherReconstruction.PeifferMarkedFullUnmarkedBKSCocycle31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSFixedPhiSameUnit31

/-! Obtain the same old correction equation before instantiating either
of the original denominator/fraction arguments. -/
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

def literalFullCubic_sameChoiceD2SameUnit31
    (i : A.Unmarked G) (j : B.Unmarked J) (φ : A₁ ≃ₐ[k] A₂)
    (hφ : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.corresponds i j φ) :=
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  let L := P.chart.intrinsic Q.chart φ
  let s := actualPeifferTaylorChoice i
  let t := actualPeifferTaylorChoice j
  L.literalFullCubic_sameUnitEquation_relabel31
    ((i.read.coefficient s).cycle s) ((j.read.coefficient t).cycle t)
    (literalFullCubicCocycle_eq31 i) (literalFullCubicCocycle_eq31 j)
    (literalActualBKS_sameChoiceD2_sameUnit31 i j φ hφ)

#print axioms literalFullCubic_sameChoiceD2SameUnit31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
