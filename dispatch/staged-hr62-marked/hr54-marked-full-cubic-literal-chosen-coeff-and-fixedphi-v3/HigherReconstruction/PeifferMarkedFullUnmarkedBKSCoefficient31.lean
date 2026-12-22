import HigherReconstruction.PeifferMarkedFullSameChoiceCubicCoefficient31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSCocycle31

/-! The actual full-Q cubic read in this exact original chosen coefficient. -/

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

def literalFullCubicCoefficientAt31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let P := Standard.target k A.locus.generator A.res
    Omega k P.R := by
  letI := A.active
  let W := W₁
  let t := actualPeifferTaylorChoice i
  exact (i.read.coefficient t).e ((fullHminus W).symm
    (markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W t x y z)))

theorem literalFullCubicCoefficient_sameNative31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    literalFullCubicCoefficientAt31 i x y z = (actualNativeBKSCocycle31 i).val x y z := by
  letI := A.active
  let W := W₁
  let P := Standard.target k A.locus.generator A.res
  let t := actualPeifferTaylorChoice i
  let p : PeifferBridge.Coefficients (balanced W) t P.chart.actions := i.read.coefficient t
  have hFull : literalFullCubicCoefficientAt31 i x y z =
      (TwoTerm.minimal p t).val x y z := by
    change p.e ((fullHminus W).symm
      (markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W t x y z))) =
        (TwoTerm.minimal p t).val x y z
    exact markedFullSameChoiceCubic_minimal_read31 (C := Subring.center P.R)
      (M := Omega k P.R) (a := P.chart.actions) W t p x y z
  have hNative : (actualNativeBKSCocycle31 i : P.chart.actions.cycles) =
      TwoTerm.minimal p t := actualNativeBKSCocycle_sameChoice31 i
  exact hFull.trans (congrArg (fun a : P.chart.actions.cycles => a.val x y z) hNative).symm

#print axioms literalFullCubicCoefficient_sameNative31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
