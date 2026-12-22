import HigherReconstruction.HHBarCharHExtPolarSlice
import Mathlib.RingTheory.Ideal.Quotient.Operations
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

open Axis.Residual Axis.Residual.Small PointRecovery.Corner PointRecovery.Morita
open FormalShiftDerivatives Axis.MatrixBar.FirstJet

namespace Polar
variable [Fintype J] {y w : J → I} {o : Option I} {T : Finset I} {i : I}

/-- Formal contact equivalence of actual power-series equations. The two
sets of variables need not be definitionally the same type. -/
def Contact {I J : Type*} (f : P k I) (g : P k J) : Prop :=
  ∃ (e : P k I ≃ₐ[k] P k J) (u : P k J), IsUnit u ∧ e f = u * g

abbrev Hyp {I : Type*} (f : P k I) := P k I ⧸ Ideal.span {f}

namespace Contact
variable {L : Type*} {f : P k I} {g : P k J} {h : P k L}

theorem refl (f : P k I) : Contact f f := ⟨AlgEquiv.refl,1,isUnit_one,(one_mul f).symm⟩

theorem trans (s : Contact f g) (t : Contact g h) : Contact f h := by
  obtain ⟨E,u,hu,e⟩ := s
  obtain ⟨G,v,hv,q⟩ := t
  refine ⟨E.trans G,G u * v,(hu.map G).mul hv,?_⟩
  rw [AlgEquiv.trans_apply,e,map_mul,q,mul_assoc]

theorem symm (s : Contact f g) : Contact g f := by
  obtain ⟨E,_,⟨u,rfl⟩,e⟩ := s
  refine ⟨E.symm,E.symm (↑u⁻¹ : P k J),(u⁻¹).isUnit.map E.symm,?_⟩
  apply E.injective
  rw [E.apply_symm_apply,map_mul,E.apply_symm_apply,e,←mul_assoc,Units.inv_mul,one_mul]

theorem zero_iff (s : Contact f g) : f=0 ↔ g=0 := by
  obtain ⟨E,_,⟨u,rfl⟩,e⟩ := s
  rw [← E.injective.eq_iff,map_zero,e]
  constructor
  · intro d
    have r := congrArg (fun z => (↑u⁻¹:P k J)*z) d
    simpa [←mul_assoc] using r
  · rintro rfl; exact mul_zero _

theorem quotient (s : Contact f g) : Nonempty (Hyp f ≃ₐ[k] Hyp g) := by
  obtain ⟨E,_,⟨u,rfl⟩,e⟩ := s
  refine ⟨Ideal.quotientEquivAlg _ _ E ?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {g} = Ideal.span {E f}
  rw [e]
  rw [le_antisymm_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨⟨↑u⁻¹,?_⟩,⟨↑u,mul_comm _ _⟩⟩
  rw [mul_comm _ (↑u⁻¹ : P k J),←mul_assoc,Units.inv_mul,one_mul]

#print axioms trans
#print axioms symm
#print axioms quotient
end Contact
end Polar
end HExt
end HigherReconstruction.Characteristic.K
