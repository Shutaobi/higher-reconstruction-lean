import HigherReconstruction.HHBarCharCentral
import HigherReconstruction.DiagonalRegularCoefficients

/-! Erasure in one omitted variable on the actual Laurent-valued
endomorphism matrices, preserving each integral weight. -/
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
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

def eraseL (k : Type*) [Field k] (i : I) : Target k I →+* Target k I :=
  AddMonoidAlgebra.mapRangeRingHom ℤ (FormalCoordinateErasure.erase {i})

def wipe (k : Type*) [Field k] (i : I) : ordinary k I →+* ordinary k I :=
  changeRing I (eraseL k i)

omit [Fintype I] in
theorem eraseL_apply (i : I) (x : Target k I) (q : ℤ) :
    eraseL k i x q = FormalCoordinateErasure.erase {i} (x q) := by
  rw [eraseL,AddMonoidAlgebra.mapRangeRingHom_apply]

omit [Fintype I] in
theorem eraseL_single (i : I) (z : P k I) (q : ℤ) :
    eraseL k i (AddMonoidAlgebra.single q z) =
    AddMonoidAlgebra.single q (FormalCoordinateErasure.erase {i} z) := by
  apply Finsupp.ext
  intro r
  rw [eraseL_apply,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply]
  split <;> simp

omit [Fintype I] in
theorem eraseL_coord (i j : I) : eraseL k i (coord k j) =
    if j = i then 0 else coord k j := by
  simp only [coord,eraseL_single,erase_X,Finset.mem_singleton]
  split <;> simp

theorem wipe_wt (i : I) {f : ordinary k I} (h : wt n f) : wt n (wipe k i f) := by
  intro a b q hq
  change coeffs (changeRing I (eraseL k i) f) a b q = _
  rw [change_coeffs,eraseL_apply,show coeffs f a b q = 0 from h a b q hq,map_zero]

theorem wipe_idem (i : I) (f : ordinary k I) : wipe k i (wipe k i f) = wipe k i f := by
  apply coeffs_ext
  intro a b
  rw [wipe,change_coeffs,change_coeffs]
  apply Finsupp.ext
  intro q
  rw [eraseL_apply,eraseL_apply,← erase_insert,Finset.insert_eq_of_mem (Finset.mem_singleton_self i)]

theorem commute (i j : I) (f : ordinary k I) :
    wipe k i (wipe k j f) = wipe k j (wipe k i f) := by
  apply coeffs_ext
  intro a b
  simp only [wipe,change_coeffs]
  apply Finsupp.ext
  intro q
  simp only [eraseL_apply,← erase_insert]
  rw [Finset.pair_comm]

theorem wipe_include (i : I) (x : End k I) : wipe k i (includeC k I x) = includeC k I x := by
  apply coeffs_ext
  intro a b
  rw [wipe,includeC,change_coeffs,change_coeffs]
  apply Finsupp.ext
  intro q
  rw [eraseL_apply,residueSection,AddMonoidAlgebra.mapRangeRingHom_apply,erase_C]

omit [DecidableEq I] in
theorem coord_reg (i : I) (f : ordinary k I) (h : coord k i • f = 0) : f = 0 := by
  apply coeffs_ext
  intro a b
  have e := congrArg (fun y : ordinary k I => coeffs y a b) h
  have z : coeffs (0 : ordinary k I) a b = 0 := by simp [coeffs]
  change coeffs (coord k i • f) a b = coeffs (0 : ordinary k I) a b at e
  rw [coeffs_smul,z] at e
  rw [z]
  exact laurent_const_regular _ (FormalCoordinateErasure.coordinate_regular i) _ e

omit [DecidableEq I] in
theorem coord_inj (i : I) {f g : ordinary k I} (h : coord k i • f = coord k i • g) :
    f = g := sub_eq_zero.mp (coord_reg i (f-g) (by rw [smul_sub,h,sub_self]))

omit [DecidableEq I] in
theorem coord_wt (i : I) {f : ordinary k I} (h : wt n (coord k i • f)) : wt n f := by
  intro a b q hq
  have e : coeffs (coord k i • f) a b q = 0 := h a b q hq
  rw [coeffs_smul,coord,AddMonoidAlgebra.single_zero_mul_apply] at e
  exact FormalCoordinateErasure.coordinate_regular i _ e

omit [Fintype I] in
theorem divisionL (i : I) (x : Target k I) :
    ∃ y, coord k i * y = x - eraseL k i x := by
  have z : divideX i (0 : P k I) = 0 := by
    apply MvPowerSeries.ext
    intro n
    change coeff (n + bump i) (0 : P k I) = _
    rw [map_zero,map_zero]
  refine ⟨Finsupp.mapRange (divideX i) z x,?_⟩
  apply Finsupp.ext
  intro q
  rw [coord,AddMonoidAlgebra.single_zero_mul_apply,Finsupp.mapRange_apply,Finsupp.sub_apply,
    eraseL_apply,erase_single_difference]

theorem division (i : I) (f : ordinary k I) :
    ∃ g, coord k i • g = f - wipe k i f := by
  classical
  choose y h using fun a b => divisionL i (coeffs f a b)
  let e := LinearMap.toMatrixAlgEquiv (exteriorPiBasis (Target k I) I)
  refine ⟨e.symm y,?_⟩
  apply coeffs_ext
  intro a b
  have g : coeffs (e.symm y) a b = y a b := by
    rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply]
    exact congrArg (fun x => x a b) (e.apply_symm_apply y)
  rw [coeffs_smul,g,h]
  have s : coeffs (f - wipe k i f) a b = coeffs f a b - coeffs (wipe k i f) a b := by
    simp only [coeffs,LinearMap.sub_apply,map_sub,Finsupp.sub_apply]
  rw [s,wipe,change_coeffs]

#print axioms wipe_wt
#print axioms coord_reg
#print axioms division
end Axis
end HigherReconstruction.Characteristic.K
