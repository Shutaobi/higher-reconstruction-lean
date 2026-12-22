import HigherReconstruction.PeifferMarkedFullUnmarkedBKSVacuumCoefficient31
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
  exact literalFullCubicCoordinateValue31 W i.read t x y z

theorem literalFullCubicCoefficient_sameNative31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    literalFullCubicCoefficientAt31 i x y z = (actualNativeBKSCocycle31 i).val x y z := by
  letI := A.active
  let W := W₁
  let t := actualPeifferTaylorChoice i
  let q : {u : W.piece 1 // W.d u.val = 0} := actualNativeBKSInput31 i x y z
  have hq : literalRawSignedBKSProjection31 W t x y z q.val.val :=
    literalFullNativeBKSCycle_project31 i x y z
  have h : literalFullCubicCoefficientAt31 i x y z = actualNativeBKSCoefficient31 i x y z :=
    literalFullCubicCoordinateValue_vacuum31 W i.read t x y z q.val q.property hq
  exact h.trans (actualNativeBKSCocycle_eval31 i x y z).symm

#print axioms literalFullCubicCoefficient_sameNative31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
