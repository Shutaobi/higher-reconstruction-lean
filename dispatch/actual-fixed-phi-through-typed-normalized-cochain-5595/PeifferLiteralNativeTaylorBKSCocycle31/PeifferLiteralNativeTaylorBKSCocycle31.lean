import HigherReconstruction.PeifferLiteralBKSCocyclePack31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSCoefficient31

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k










/-- The defining function really is the original signed class evaluation
on every input. Generic normalized packaging consumes only the verified
pointwise identity, before any concrete chart is unfolded. -/
def actualNativeBKSCocycle31 (i : A.Unmarked G) :=
  letI := A.active
  let P := Standard.target k A.locus.generator A.res
  let t := actualPeifferTaylorChoice i
  P.chart.actions.literalCopyCycle31 (TwoTerm.minimal (i.read.coefficient t) t)
    (actualNativeBKSCoefficient31 i) (actualNativeBKSCoefficient_sameChoice31 i)

theorem actualNativeBKSCocycle_sameChoice31 (i : A.Unmarked G) :
    letI := A.active
    let t := actualPeifferTaylorChoice i
    actualNativeBKSCocycle31 i = TwoTerm.minimal (i.read.coefficient t) t := by
  letI := A.active
  let P := Standard.target k A.locus.generator A.res
  let t := actualPeifferTaylorChoice i
  exact P.chart.actions.literalCopyCycle_eq31 (TwoTerm.minimal (i.read.coefficient t) t)
    (actualNativeBKSCoefficient31 i) (actualNativeBKSCoefficient_sameChoice31 i)

theorem actualNativeBKSCocycle_eval31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    (actualNativeBKSCocycle31 i).val x y z = actualNativeBKSCoefficient31 i x y z := by
  letI := A.active
  let P := Standard.target k A.locus.generator A.res
  let t := actualPeifferTaylorChoice i
  exact P.chart.actions.literalCopyCycle_read31 (TwoTerm.minimal (i.read.coefficient t) t)
    (actualNativeBKSCoefficient31 i) (actualNativeBKSCoefficient_sameChoice31 i) x y z

#print axioms actualNativeBKSCocycle31
#print axioms actualNativeBKSCocycle_sameChoice31
#print axioms actualNativeBKSCocycle_eval31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
