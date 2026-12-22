import HigherReconstruction.PeifferMarkedFullUnmarkedBKSCocycle31
import HigherReconstruction.PeifferLiteralNativeTaylorBKSFixedPhi31

/-! The same fixed ordinary isomorphism compares the cyclic submodules
computed by the actual full-Q signed cubics. -/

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

theorem literalFullCubic_fixedPhi_iff31
    (i : A.Unmarked G) (j : B.Unmarked J) (φ : A₁ ≃ₐ[k] A₂) :
    letI := A.active
    letI := B.active
    let P := Standard.target k A.locus.generator A.res
    let Q := Standard.target k B.locus.generator B.res
    HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.corresponds i j φ ↔
      (P.chart.intrinsic Q.chart φ).change.transportEquiv '' (literalFullCubicCyclicLine31 i) =
        literalFullCubicCyclicLine31 j := by
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  exact (literalActualBKSCyclic_fixedPhi_iff31 i j φ).trans
    (literal_fixed_image_of_line_equalities31
      (P.chart.intrinsic Q.chart φ).change.transportEquiv
      (literalFullCubicCyclicLine_eq31 i) (literalFullCubicCyclicLine_eq31 j)).symm

#print axioms literalFullCubic_fixedPhi_iff31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
