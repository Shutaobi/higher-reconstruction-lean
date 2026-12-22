import HigherReconstruction.PeifferMarkedFullUnmarkedBKSCoefficient31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSCyclicLine31

/-! Use the genuine selected normalized cocycle, now with the actual full-Q
coefficient as its defining function; retain the original cyclic line. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}

local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k

def literalFullCubicCocycle31 (i : A.Unmarked G) :=
  letI := A.active
  let P := Standard.target k A.locus.generator A.res
  P.chart.actions.literalCopyCycle31 (actualNativeBKSCocycle31 i)
    (literalFullCubicCoefficientAt31 i) (literalFullCubicCoefficient_sameNative31 i)

theorem literalFullCubicCocycle_eq31 (i : A.Unmarked G) :
    letI := A.active
    literalFullCubicCocycle31 i = actualNativeBKSCocycle31 i := by
  letI := A.active
  let P := Standard.target k A.locus.generator A.res
  exact P.chart.actions.literalCopyCycle_eq31 (actualNativeBKSCocycle31 i)
    (literalFullCubicCoefficientAt31 i) (literalFullCubicCoefficient_sameNative31 i)

def literalFullCubicCyclicLine31 (i : A.Unmarked G) :
    letI := A.active
    let P := Standard.target k A.locus.generator A.res
    Set P.chart.actions.HH3 := by
  letI := A.active
  let P := Standard.target k A.locus.generator A.res
  exact FixedPhi.cyclic (Subring.center P.R) (P.chart.actions.kappa (literalFullCubicCocycle31 i))

theorem literalFullCubicCyclicLine_eq31 (i : A.Unmarked G) :
    letI := A.active
    literalFullCubicCyclicLine31 i = actualNativeBKSCyclicLine31 i := by
  letI := A.active
  let P := Standard.target k A.locus.generator A.res
  exact congrArg (fun g : P.chart.actions.cycles =>
    FixedPhi.cyclic (Subring.center P.R) (P.chart.actions.kappa g)) (literalFullCubicCocycle_eq31 i)

#print axioms literalFullCubicCocycle_eq31
#print axioms literalFullCubicCyclicLine_eq31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
