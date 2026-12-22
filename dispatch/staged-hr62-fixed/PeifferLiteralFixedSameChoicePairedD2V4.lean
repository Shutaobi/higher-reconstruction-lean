import HigherReconstruction.PeifferLiteralFixedSameChoicePairedD2Core
import HigherReconstruction.PeifferLiteralFixedSameChoiceD2Equation
import HigherReconstruction.PeifferLiteralFixedPhiRelabelSquare

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 300000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 95000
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

/-- The inferred proposition is the generic paired normalized D₂ statement
with the selected native choices and the two literal fractions substituted.
In particular one epsilon and one cochain work on the entire point family. -/
def literalFixedSameChoicePairedD2 (i : A.Unmarked G) (j : B.Unmarked J)
    (φ : A₁ ≃ₐ[k] A₂)
    (hφ : HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.corresponds i j φ) :=
  letI := A.active
  letI := B.active
  let P := Standard.target k A.locus.generator A.res
  let Q := Standard.target k B.locus.generator B.res
  let W := Corner.data (C R M) k
  let Z := Corner.data (C U N) k
  let s := actualPeifferTaylorChoice i
  let t := actualPeifferTaylorChoice j
  let g := literalFixedNextDenom A φ
  let z₁ (n : ℕ) (x : A₁) :=
    literalE A (literalOwnDenom A) rfl (literalOrdinaryFraction A (literalOwnDenom A) n x)
  let z₂ (n : ℕ) (x : A₁) :=
    literalE B g (literalFixedNextRadical A B φ) (literalOrdinaryFraction B g n (φ x))
  nativeSameChoicePairedD2_ofEquation W Z P Q i.read j.read φ s t z₁ z₂
    (fun n x => literalFixedActualFraction A B φ n x)
    (literalFixedSameChoiceD2Equation i j φ hφ)

#print axioms literalFixedSameChoicePairedD2
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
