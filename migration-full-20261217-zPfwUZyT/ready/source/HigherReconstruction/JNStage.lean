import HigherReconstruction.IXGenerated
import HigherReconstruction.JNOrder

/-!
# Fixed marking first: no point comparison or Morse data needed
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 155000
local notation "S₄" => MvPowerSeries I k

open HHPrimitive COS Periodic FiniteQuotient.Standard
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 360000
variable [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  (X : NCCRData E M)
namespace NCCRData


/-- Transfer, restriction, Booth, the actual folded identification and
the stated duality comparisons. No marked VdB or geometric input. -/
abbrev Comparisons :=
    letI := noetherian E
    letI := X.finite
    letI := X.noFree
    let A := X.order
    letI : Algebra k A.S := X.coeff
    letI : IsScalarTower k A.S R := X.base
    letI : Module A.S M := X.action
    letI : IsScalarTower A.S R M := X.tower
    letI : IsScalarTower k A.S M := X.scalar
    A.Unmarked X.model

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I']
    {F : Equation k I' U} (Y : NCCRData F N)
    (φ : (C R M).A k ≃ₐ[k] (C U N).A k)
    (i : X.Comparisons) (j : Y.Comparisons)
    (iw : NCCR.IW.Criterion k) (roots : HHPrimitive.Block.RootCondition k)
    (cos :
      letI := noetherian E
      letI := X.finite
      letI := X.noFree
      let A := X.order
      letI : Algebra k A.S := X.coeff
      letI : IsScalarTower k A.S R := X.base
      letI : Module A.S M := X.action
      letI : IsScalarTower A.S R M := X.tower
      letI : IsScalarTower k A.S M := X.scalar
      letI := A.active
      COS.HasEnvelope i.transfer.M i.transfer.m)

include iw roots cos in
theorem fixed :
    letI := noetherian E
    letI := X.finite
    letI := X.noFree
    let A := X.order
    letI : Algebra k A.S := X.coeff
    letI : IsScalarTower k A.S R := X.base
    letI : Module A.S M := X.action
    letI : IsScalarTower A.S R M := X.tower
    letI : IsScalarTower k A.S M := X.scalar
    letI := noetherian F
    letI := Y.finite
    letI := Y.noFree
    let B := Y.order
    letI : Algebra k B.S := Y.coeff
    letI : IsScalarTower k B.S U := Y.base
    letI : Module B.S N := Y.action
    letI : IsScalarTower B.S U N := Y.tower
    letI : IsScalarTower k B.S N := Y.scalar
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔
      windowOver ((C R M).data k) ((C U N).data k) φ) ∧
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔ i.corresponds j φ) := by
  letI := noetherian E
  letI := X.finite
  letI := X.noFree
  let A := X.order
  letI : Algebra k A.S := X.coeff
  letI : IsScalarTower k A.S R := X.base
  letI : Module A.S M := X.action
  letI : IsScalarTower A.S R M := X.tower
  letI : IsScalarTower k A.S M := X.scalar
  letI := noetherian F
  letI := Y.finite
  letI := Y.noFree
  let B := Y.order
  letI : Algebra k B.S := Y.coeff
  letI : IsScalarTower k B.S U := Y.base
  letI : Module B.S N := Y.action
  letI : IsScalarTower B.S U N := Y.tower
  letI : IsScalarTower k B.S N := Y.scalar
  exact ⟨i.window j iw roots cos φ,i.higher j iw roots cos φ⟩

#print axioms Comparisons
#print axioms fixed
end NCCRData
end HigherReconstruction.PeifferBar.Adjoined.Modifying

