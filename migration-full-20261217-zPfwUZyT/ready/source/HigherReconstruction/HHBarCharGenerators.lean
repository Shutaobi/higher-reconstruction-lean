import HigherReconstruction.HHBarCharVacuumStep
import HigherReconstruction.HHBarCharCentral
import HigherReconstruction.HHBarCharHit
import HigherReconstruction.HHBarCharReduction

/-! Lower inclusion: actual homogeneous Koszul cycles representing the
Laurent monomials (all exponents) and the omitted directions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

variable (hb : Splits F b) (y : cycles ((probeH hb).c ()) 0)
    {A B : SourceEnd k I}

open DiagonalWord

def letter (hm : Flow.Maximal T F) (j : I) (hj : j ∈ T) :
    cycles (DiagonalForms.complex F) 1 := by
  refine ⟨⟨ExteriorAlgebra.ι (Target k I) (Pi.single (some j) 1 : TargetVectors k I),
     DiagonalWord.Form.letter (A:=P k I) (show Axis k I 1 (Pi.single (some j) 1) from .coord _)⟩,
     Subtype.ext ?_⟩
  rw [DiagonalForms.d_apply,DiagonalWick.koszul,CliffordAlgebra.contractLeft_ι,
      KoszulHessian.row_basis,diagonalWeight,free_derivative hm.1 hj,AddMonoidAlgebra.single_zero,
      map_zero]
  rfl

def monomialCycle (F : P k I) (q : ℤ) (c : k) : cycles (DiagonalForms.complex F) (2*q) := by
  let r : Target k I := residueSection k I (AddMonoidAlgebra.single q c)
  have hr : Mono (2*q) r := by
    rw [show r = AddMonoidAlgebra.single q (MvPowerSeries.C c) from
        AddMonoidAlgebra.mapRangeRingHom_single _ _ _]
    exact Mono.single _ _ rfl
  have hm : DiagonalWord.Form (Axis k I) (2*q) (r • (1 : K.Form k I)) := by
    simpa only [add_zero] using
      DiagonalWord.Form.smul hr (DiagonalWord.Form.one (A:=P k I) (Axis k I))
  refine ⟨⟨_,hm⟩,Subtype.ext ?_⟩
  rw [DiagonalForms.d_apply]
  change DiagonalWick.koszul F (r • (1 : K.Form k I)) = 0
  rw [map_smul,DiagonalWick.koszul,CliffordAlgebra.contractLeft_one,smul_zero]

omit [DecidableEq I] in
theorem unit_observe (hy : sendB hb 0 y = bUnit hb) (f : End (Coeff k I) I) :
    observe hb y 1 f = origin k I (pairing 1 f) := by
  have h : pairing (sendB hb 0 y).val.val f = read k I (y.val.val f) :=
    augment_formula hb 0 y.val f
  rw [hy] at h
  exact congrArg (origin k I) h.symm

theorem letter_value (hy : sendB hb 0 y = bUnit hb) (hm : Flow.Maximal T F)
    (hc : Clean T b) (j : I) (hj : j ∈ T) :
    small k I (value hb (DiagonalForms.lifted F (letter hm j hj)) y).val.val =
      Residual.take (Periodic k) j := by
  have he : liftEnd F (letter hm j hj).val.val = Residual.take (S k I) (some j) := by
    have e := lift_prepend hm (j:=some j) hj (normal_one F)
    rw [Residual.put,wedge_apply,mul_one,DiagonalForms.lift_one_word,mul_one] at e
    exact e
  rw [← change_take (origin k I) j]
  apply pair_at_origin
  intro f
  rw [value_actual]
  change origin k I (read k I (liftEnd F (letter hm j hj).val.val (y.val.val f))) = _
  rw [he]
  have u := observe_step hb y hc (A:=1) (B:=1) Switch.one (some j) hj f
  rw [mul_one,unit_observe hb y hy,pair_apply,one_mul,map_mul (red k I),red,dir,change_take] at u
  exact u

theorem monomial_value (hy : sendB hb 0 y = bUnit hb) (q : ℤ) (c : k) :
    small k I (value hb (DiagonalForms.lifted F (monomialCycle F q c)) y).val.val =
      scalar (AddMonoidAlgebra.single q c : Periodic k) := by
  let r := residueSection k I (AddMonoidAlgebra.single q c)
  have eq : small k I (r • (1 : ordinary k I)) =
      scalar (AddMonoidAlgebra.single q c : Periodic k) := by
    rw [small,change_smul,map_one,show origin k I r = _ from section_id I _]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  rw [←eq]
  apply pair_at_origin
  intro f
  rw [value_actual]
  change origin k I (read k I (liftEnd F (r • (1 : K.Form k I)) (y.val.val f))) = _
  rw [lift_smul,DiagonalForms.lift_one_word,LinearMap.smul_apply,map_smul,smul_S,
    specialize_section,map_mul (origin k I)]
  change origin k I r * observe hb y 1 f = _
  rw [unit_observe hb y hy,pair_apply,pair_apply,smul_mul_assoc,map_smul,smul_eq_mul,
      map_mul (origin k I)]

#print axioms letter_value
#print axioms monomial_value
end HigherReconstruction.Characteristic.K
