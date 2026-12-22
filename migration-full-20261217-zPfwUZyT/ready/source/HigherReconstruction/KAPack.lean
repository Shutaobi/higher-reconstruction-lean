import HigherReconstruction.IWOrder
import HigherReconstruction.JQSection
import HigherReconstruction.JXOrder

/-!
# The actual unlabelled transfer and completed local-duality inputs at this one order
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)


open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule


/-- The two endomorphism algebras are not identified on H⁰ in advance.
The first chart is reconstructed from the unital unary coefficient; the
duality is required only at the support on the actual reduced algebra. -/
structure ActualInputs where
  kadeishvili : letI := A.active; NCCR.Input ((C R M).data k)
  bcl : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k)
  L : AlgebraDG k
  booth : Booth (full ((C R M).data k)) L
  path : COS.Zigzag (Roll.L k G.F) L
  ar : A.ARAt G
  dual : A.stacksAt

namespace ActualInputs
variable {A G} (i : A.ActualInputs G)

def unmarked : A.Unmarked G := by
  letI := A.active
  exact {
    transfer := NCCR.Input.transfer ((C R M).data k) i.kadeishvili
    bcl := i.bcl
    L := i.L
    booth := i.booth
    path := i.path
    ar := i.ar
    ld := A.toCitation (A.completedOfStacks i.dual) }

theorem unary_read (x : letI := A.active; i.unmarked.transfer.M.zeroLetters) :
    letI := A.active
    i.unmarked.transfer.M.zeroCoordinates x =
      fullH0 ((C R M).data k) (NCCR.Input.unaryZero ((C R M).data k) i.kadeishvili x) := by
  letI := A.active
  exact NCCR.Input.read ((C R M).data k) i.kadeishvili x

def represent : (C R M).A k →ₗ[k] Γ := by
  letI := A.active
  exact NCCR.Input.sectionMap ((C R M).data k) i.kadeishvili

theorem representative_one : i.represent 1 = 1 := by
  letI := A.active
  exact NCCR.Input.sectionUnit ((C R M).data k) i.kadeishvili

theorem representative_read (a : (C R M).A k) : (C R M).read k (i.represent a) = a := by
  letI := A.active
  exact NCCR.Input.split ((C R M).data k) i.kadeishvili a

theorem seed (s : (balanced ((C R M).data k)).Choice) :
    (i.unmarked.coefficient s).seed = A.hull.seed := rfl

#print axioms unmarked
#print axioms unary_read
#print axioms represent
#print axioms representative_one
#print axioms representative_read
#print axioms seed
end ActualInputs
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
