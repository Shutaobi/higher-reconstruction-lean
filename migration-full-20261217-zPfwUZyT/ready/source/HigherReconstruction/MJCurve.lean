import HigherReconstruction.MIFixed
import HigherReconstruction.JKCompare

/-!
# §7.4: from the chosen one-curve cover to ordinary recognition and actual support
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)

open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)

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
open ResidueDual.Node.Chart
variable [CharZero k] [IsEmpty (Corner R M)] {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 310000

/-- The only initial dg model requirement is a one-sided theorem
at the specific augmented ordinary ring, and only off the isolated case. -/
structure CutLeg (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
    (E : Equation k I R) (m : Morse k) where
  bridge : A.Unmarked G
  original : ¬ Isolated R → OneCurve.Blocks.Provides M A.res
  arm : bridge.Arm K iw E m

namespace CutLeg
variable {A G} {K : Cat.Perfect.{0,1} k} {iw : NCCR.IW.Criterion k}
  {E : Equation k I R} {m : Morse k}
  (x : CutLeg A G K iw E m)
def envelope : Prop :=
  letI := A.active
  COS.HasEnvelope x.bridge.transfer.M x.bridge.transfer.m

def presentation (nul : AffineNullstellensatz k)
    (brown : ¬ Isolated R → Single.Listed k (Stable R M))
    (h : ¬ Isolated R) : FullPresentation M A.res :=
  (OneCurve.Blocks.original inferInstance A.res (rootCondition nul)
    (brown h) (x.original h)).full A.res

end CutLeg
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart
universe z
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] (E : Equation k I R)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
local notation "S₄" => MvPowerSeries I k

open HHPrimitive COS Periodic FiniteQuotient.Standard
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 360000
variable [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  {E} (X : Evidence E M) (t : IW223.{0})
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  (m : Morse k)
namespace Evidence

/-- The S-actions, H⁰ comparison, chosen matrix factorization and
Morse frame are indexed by one E and one M. Only the remaining
comparison data are supplied, not another abstract order. -/
abbrev Cut :=
  letI := noetherian E
  letI := X.input.finite
  letI := X.input.noFree
  let A := X.order t
  letI : Algebra k A.S := X.input.coeff
  letI : IsScalarTower k A.S R := X.input.base
  letI : Module A.S M := X.input.action
  letI : IsScalarTower A.S R M := X.input.tower
  letI : IsScalarTower k A.S M := X.input.scalar
  Order.CutLeg A (X.model t) K iw E m

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I'] [DecidableEq I']
    {F : Equation k I' U} (Y : Evidence F N)
    (x : X.Cut t K iw m) (y : Y.Cut t K iw m)
    (φ : Stable R M ≃ₐ[k] Stable U N)
    (cos :
        letI := noetherian E
        letI := X.input.finite
        letI := X.input.noFree
        let A := X.order t
        letI : Algebra k A.S := X.input.coeff
        letI : IsScalarTower k A.S R := X.input.base
        letI : Module A.S M := X.input.action
        letI : IsScalarTower A.S R M := X.input.tower
        letI : IsScalarTower k A.S M := X.input.scalar
        x.envelope)
    (brown : ¬ Isolated R → Single.Listed k (Stable R M))

variable {h l : Type} {L : Type z} [Field h] [CharZero h] [Field l] [CharZero l]
  [Field L] [LinearOrder L]

include cos brown in
theorem cut_curve :
    letI := noetherian E
    letI := X.input.finite
    letI := X.input.noFree
    let A := X.order t
    letI : Algebra k A.S := X.input.coeff
    letI : IsScalarTower k A.S R := X.input.base
    letI : Module A.S M := X.input.action
    letI : IsScalarTower A.S R M := X.input.tower
    letI : IsScalarTower k A.S M := X.input.scalar
    letI := noetherian F
    letI := Y.input.finite
    letI := Y.input.noFree
    let B := Y.order t
    letI : Algebra k B.S := Y.input.coeff
    letI : IsScalarTower k B.S U := Y.input.base
    letI : Module B.S N := Y.input.action
    letI : IsScalarTower B.S U N := Y.input.tower
    letI : IsScalarTower k B.S N := Y.input.scalar
    E.TransferLaws F m x.arm.raw h l L →
    (Isolated R ↔ Isolated U) ∧ (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
        x.bridge.corresponds y.bridge (OneCurve.stated φ)) ∧
    (∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
      fullOver ((C R M).data k) ((C U N).data k) ψ ∧ x.bridge.corresponds y.bridge ψ) ∧
    Nonempty (Cat.Path x.arm.realized.world y.arm.realized.world) ∧
    Nonempty (Cat.Path (Cat.closedWorld x.arm.realized.world x.arm.realized.residue)
      (Cat.closedWorld y.arm.realized.world y.arm.realized.residue)) ∧
    E.OriginalProfile F m ∧ Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
    Fintype.card I = Fintype.card I' ∧ Characteristic.K.HExt.Polar.Contact E.F F.F ∧
    Nonempty (R ≃ₐ[k] U) := by
  letI := noetherian E
  letI := X.input.finite
  letI := X.input.noFree
  let A := X.order t
  letI : Algebra k A.S := X.input.coeff
  letI : IsScalarTower k A.S R := X.input.base
  letI : Module A.S M := X.input.action
  letI : IsScalarTower A.S R M := X.input.tower
  letI : IsScalarTower k A.S M := X.input.scalar
  letI := noetherian F
  letI := Y.input.finite
  letI := Y.input.noFree
  let B := Y.order t
  letI : Algebra k B.S := Y.input.coeff
  letI : IsScalarTower k B.S U := Y.input.base
  letI : Module B.S N := Y.input.action
  letI : IsScalarTower B.S U N := Y.input.tower
  letI : IsScalarTower k B.S N := Y.input.scalar
  refine fun W => ?_
  have β : ¬ Isolated U → Single.Listed k (Stable U N) := fun hn =>
    listed_change φ (brown (fun h => hn ((OneCurve.shared A B φ).mp h)))
  obtain ⟨ψ,full,origin,matchψ⟩ := x.bridge.choose_lift y.bridge iw cos φ W.ch W.nul brown
    (x.presentation W.nul brown) (y.presentation W.nul β)
  have a := x.bridge.fixed_cut (K:=K) (iw:=iw) (j:=y.bridge) (cos:=cos) (φ:=ψ)
    (E:=E) (F:=F) (m:=m) (x:=x.arm) (y:=y.arm) (W:=W)
  exact ⟨OneCurve.shared A B φ,x.bridge.marked y.bridge iw cos φ W.nul,
    ⟨ψ,origin,full,matchψ⟩,a.2.2 matchψ⟩

end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.CutLeg
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.CutLeg.envelope
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.CutLeg.presentation
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.Cut
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.cut_curve
