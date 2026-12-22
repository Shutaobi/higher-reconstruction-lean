import HigherReconstruction.HHBarCharAbsoluteImage
import HigherReconstruction.HHBarCharBridge
import HigherReconstruction.HHBarCharStrictSection

/-!
## Lemma 2.3 for the actual reduced dg algebra
The statement simultaneously records the image under the honest
graded identification with H(End(K)), the bracket-closed kernel
and the zero bracket of the strict central lifts. No supplied dg
resolution, naturality, comparison or formality hypothesis.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar


open DiagonalBar (Test Grade θ theta_grade bd twist_as_sign)
variable [CharZero k] (ad : Adapted T b)

open DiagonalEnriched
open DiagonalBar (baseTest markedTest coeval_on_unit)
variable (hb : Splits F b)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2)
  (hm : Flow.Maximal T F)

theorem section_value {u : End k I} (hu : u ∈ central k T) (hw : wt (p+1) u) :
    (pointCycle ad ((source ad).bar.empty p (sectionCycle ad hu hw))).val.val =
      includeC k I u := by
  change realize k T (put g p (centralLetter hu hw) 1) = _
  rw [put_one,realize_letter,decode_center]

include hb h hm in
theorem barCriterion (x : cycles (ordinaryK b) (p+1)) :
    (∃ z, pointIso ad p ((source ad).bar.chi p z) = cls (ordinaryK b) (p+1) x) ↔
      small k I x.val.val ∈ central k T := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu⟩ := bar_image ad hb (canonical hb h) z
    exact (image_diagonal hb h hm ad x).mp ⟨u,hu.trans hz⟩
  · intro hx
    refine ⟨(source ad).bar.cls p (sectionCycle ad hx (small_wt x.val.property)),?_⟩
    rw [pointIso_cls]
    apply class_at_origin
    rw [section_value,section_C]

/-- Reduction at the origin of the actual cohomology of B₀, after
the canonical primitive-complex comparison. -/
def atOrigin (hc : Clean T b) (p : ℤ) :
    (source ad).bar.H p →+ End k I :=
  let f : DiagonalClasses.H (ordinaryK b) (p+1) →+ End k I := {
    toFun := Quotient.lift (fun x => small k I x.val.val)
      (fun x y h => same_small hc x y (Quotient.sound h))
    map_zero' := map_zero (small k I)
    map_add' x y := by
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      exact map_add (small k I) x.val.val y.val.val }
  f.comp (pointIso ad p).toLinearMap.toAddMonoidHom

theorem atOrigin_point (hc : Clean T b) (x : (source ad).bar.pointCycles p) :
    atOrigin ad hc p ((source ad).bar.point p x) = small k I (pointCycle ad x).val.val := rfl

theorem atOrigin_injective (hc : Clean T b) (p : ℤ) : Function.Injective (atOrigin ad hc p) := by
  intro x y e
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  apply (pointIso ad p).injective
  exact class_at_origin (pointCycle ad x) (pointCycle ad y) e

theorem atOrigin_wt (hc : Clean T b) (x : (source ad).bar.H p) :
    wt (p+1) (atOrigin ad hc p x) := by
  induction x using Quotient.inductionOn with | _ x =>
  exact small_wt (pointCycle ad x).val.property

theorem atOrigin_section (hc : Clean T b) {u : End k I} (hu : u ∈ central k T)
    (hw : wt (p+1) u) :
    atOrigin ad hc p ((source ad).bar.chi p ((source ad).bar.cls p (sectionCycle ad hu hw))) = u := by
  rw [AlgebraBar.chi_mk,atOrigin_point,section_value,section_C]

include hb h hm in
theorem exact_image (p : ℤ) (x : (source ad).bar.H p) :
    (∃ z, (source ad).bar.chi p z = x) ↔
      atOrigin ad ⟨ad,minimal_split hb (nonlinear_origin h)⟩ p x ∈ central k T := by
  induction x using Quotient.inductionOn with | _ x =>
  change (∃ z, (source ad).bar.chi p z = (source ad).bar.point p x) ↔
    small k I (pointCycle ad x).val.val ∈ central k T
  rw [← barCriterion ad hb h hm (pointCycle ad x)]
  exact exists_congr fun z => ⟨fun e => congrArg (pointIso ad p) e,fun e => (pointIso ad p).injective e⟩

include hm in
theorem lemma23 :
    (∀ p (x : (source ad).bar.H p), (∃ z, (source ad).bar.chi p z = x) ↔
      atOrigin ad ⟨ad,minimal_split hb (nonlinear_origin h)⟩ p x ∈ central k T) ∧
    (∀ p q (x : (source ad).bar.HH p) (y : (source ad).bar.HH q),
      (source ad).bar.chi p x = 0 → (source ad).bar.chi q y = 0 →
      (source ad).bar.chi (p+q) ((source ad).bar.bracket p q x y) = 0) ∧
    (∀ p q (u v : End k I) (hu : u ∈ central k T) (hw : wt (p+1) u)
      (hv : v ∈ central k T) (hg : wt (q+1) v),
      (source ad).bar.bracket p q ((source ad).bar.cls p (sectionCycle ad hu hw))
        ((source ad).bar.cls q (sectionCycle ad hv hg)) = 0) :=
  ⟨exact_image ad hb h hm,fun _ _ _ _ => (source ad).bar.kernel_closed,
    fun _ _ _ _ hu hw hv hg => section_bracket ad hu hw hv hg⟩

#print axioms section_value
#print axioms barCriterion
#print axioms atOrigin_injective
#print axioms atOrigin_wt
#print axioms atOrigin_section
#print axioms exact_image
#print axioms lemma23
#check lemma23
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
