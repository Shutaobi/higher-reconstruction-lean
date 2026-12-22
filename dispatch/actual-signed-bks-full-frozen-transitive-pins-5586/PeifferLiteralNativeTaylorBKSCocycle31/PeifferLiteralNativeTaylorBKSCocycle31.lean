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










/-- The cochain is the actual signed word-class evaluation on all inputs.
The proof, but not its defining function, uses the matching normalized
same-Choice cocycle. -/
def actualNativeBKSCocycle31 (i : A.Unmarked G) :
    letI := A.active
    let P := Standard.target k A.locus.generator A.res
    P.chart.actions.cycles := by
  letI := A.active
  let t := actualPeifferTaylorChoice i
  let m := TwoTerm.minimal (i.read.coefficient t) t
  refine ⟨actualNativeBKSCoefficient31 i, ?_⟩
  have h : actualNativeBKSCoefficient31 i = m.val :=
    funext fun x => funext fun y => funext fun z => actualNativeBKSCoefficient_sameChoice31 i x y z
  exact h.symm ▸ m.property

theorem actualNativeBKSCocycle_sameChoice31 (i : A.Unmarked G) :
    letI := A.active
    let t := actualPeifferTaylorChoice i
    actualNativeBKSCocycle31 i = TwoTerm.minimal (i.read.coefficient t) t := by
  letI := A.active
  exact Subtype.ext (funext fun x => funext fun y => funext fun z =>
    actualNativeBKSCoefficient_sameChoice31 i x y z)

#print axioms actualNativeBKSCocycle31
#print axioms actualNativeBKSCocycle_sameChoice31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
