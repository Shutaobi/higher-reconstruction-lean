import HigherReconstruction.HHBarCharHExtCorrect
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

theorem scalar_wt {a : Periodic k} (ha : Mono n a) :
    wt n (scalar a : DiagonalMixed.End k I) :=
  fun i j => scalar_coord (exteriorPiBasis (Periodic k) I) (len I) i j ha

theorem Deep.lifts (d : Deep b) {x : DiagonalMixed.End k I} (hx : wt n x) (h : Commutes x) :
    (∃ z : Λ (Periodic k) I,represent (Periodic k) I z=x) ∧
    (∃ f : ordinary k I, wt n f ∧ delta (D b) f=0 ∧ small k I f=x) := by
  refine generate (fun n x =>
    (∃ z : Λ (Periodic k) I,represent (Periodic k) I z=x) ∧
    (∃ f : ordinary k I, wt n f ∧ delta (D b) f=0 ∧ small k I f=x)) ?_ ?_ ?_ hx h
  · intro m a ha
    exact ⟨⟨algebraMap _ _ a,(represent _ _).commutes a⟩,
      ⟨includeC k I (scalar a),includeC_wt (scalar_wt ha),
        by rw [includeC,change_scalar,delta_scalar],section_C _⟩⟩
  · rintro m y z ⟨⟨s,e⟩,⟨f,hf,df,ef⟩⟩ ⟨⟨t,g⟩,⟨r,hr,dr,er⟩⟩
    exact ⟨⟨s+t,by rw [map_add,e,g]⟩,⟨f+r,hf.add hr,by rw [map_add,df,dr,add_zero],
      by rw [map_add,ef,er]⟩⟩
  · rintro m i y ⟨⟨z,e⟩,⟨f,hf,df,ef⟩⟩
    obtain ⟨a,ha,ea⟩ := d.split i
    refine ⟨⟨make _ i z,by rw [letter,e]⟩,⟨corrected i a*f,?_,
      by rw [delta_mul,corr_d ha,df,zero_mul,mul_zero,zero_add],
      by rw [map_mul,corr_reduce i ea,ef]⟩⟩
    have hw := (corr_wt i a).mul hf
    rwa [show 1+(m-1)=m by omega] at hw

/-- Surjectivity on all ℤ-graded pieces and exact identification of the
closed-fibre image. There are no assumptions on a chosen representative. -/
theorem Deep.image (d : Deep b) {x : DiagonalMixed.End k I} (hx : wt n x) :
    (∃ f : ordinary k I, wt n f ∧ delta (D b) f=0 ∧ small k I f=x) ↔
    (∃ z : Λ (Periodic k) I,represent (Periodic k) I z=x) := by
  constructor
  · rintro ⟨f,_,df,rfl⟩
    exact (d.lifts hx (d.commutes df)).1
  · rintro ⟨z,rfl⟩
    exact (d.lifts hx (image_commutes z)).2

#print axioms Deep.lifts
#print axioms Deep.image
end HExt
end HigherReconstruction.Characteristic.K
