import HigherReconstruction.PeifferLiteralNativeTaylorGammaCoefficientJoin

/-! Explicit inverse-suspension sign at the actual native basis, with the original cycle transport. -/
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










section WordTransport
variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)

/-- Sign change is carried by the actual old word representative of the
negative original cycle, not by identifying arbitrary cycle classes. -/
theorem actualVacuumWord_neg (q : W.piece 1) (h : W.d q.val = 0) :
    BarRead.word W (actualVacuumCycle W (-q) (by
      change W.d (-q.val) = 0
      rw [map_neg,h,neg_zero])) =
      -BarRead.word W (actualVacuumCycle W q h) := by
  apply Subtype.ext
  change W.in1 (W.out1 (-q.val)) = -(W.in1 (W.out1 q.val))
  rw [map_neg,map_neg]

/-- Apply the actual class quotient and the chosen coefficient linear map
after changing the sign on the original transported word. -/
theorem actualVacuumCoefficient_neg
    {P : Pack k W.words.fragment.H0} (p : Represents W P)
    (q : W.piece 1) (h : W.d q.val = 0) :
    p.e (Periodic.cls (full W) (-1) (BarRead.word W (actualVacuumCycle W (-q) (by
      change W.d (-q.val) = 0
      rw [map_neg,h,neg_zero])))) =
      -(p.e (Periodic.cls (full W) (-1) (BarRead.word W (actualVacuumCycle W q h)))) := by
  rw [actualVacuumWord_neg W q h,map_neg,map_neg]
end WordTransport

#print axioms actualVacuumWord_neg
#print axioms actualVacuumCoefficient_neg
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
