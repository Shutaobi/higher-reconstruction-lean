import HigherReconstruction.HHBarCharGood
import HigherReconstruction.HHBarCharDeformation
import HigherReconstruction.HHBarCharPoly

/-! Polynomial lifting for the ambient graded matrix spaces and
the reduced subspaces. Division is genuinely polynomial, by the
unique coordinate quotient before the nilpotent correction. -/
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

open Polys


abbrev coeffField (k I : Type*) [Field k] : k →+* Target k I :=
  (algebraMap (P k I) (Target k I)).comp MvPowerSeries.C

/-- Use the same scalar restriction as ordinaryK, on all matrices. -/
scoped instance (priority := high) matK (k I : Type*) [Field k] : Module k (ordinary k I) :=
  Module.compHom _ (coeffField k I)

omit [DecidableEq I] [Fintype I] in
theorem coeff_smul (t : k) (z : ordinary k I) : t • z = parameter I t • z := rfl


def overK (f : Module.End (Target k I) (ordinary k I)) : Module.End k (ordinary k I) where
  toFun := f
  map_add' := map_add f
  map_smul' t z := map_smul f (parameter I t) z

theorem wipe_smul (i : I) (t : k) (z : ordinary k I) :
    wipe k i (t • z) = t • wipe k i z := by
  rw [coeff_smul,wipe,change_smul,eraseL_parameter,coeff_smul]

def eraseK (k : Type*) [Field k] (i : I) : Module.End k (ordinary k I) where
  toFun := wipe k i
  map_add' := map_add _
  map_smul' := wipe_smul i

def quotient (k : Type*) [Field k] (i : I) : Module.End k (ordinary k I) where
  toFun z := (division i z).choose
  map_add' x y := by
    apply coord_inj i
    rw [(division i _).choose_spec,smul_add,(division i x).choose_spec,
      (division i y).choose_spec,map_add]
    abel
  map_smul' t z := by
    apply coord_inj i
    change coord k i • (division i (t • z)).choose = coord k i • (t • (division i z).choose)
    rw [(division i _).choose_spec,wipe_smul,coeff_smul,coeff_smul,coeff_smul,
       smul_comm (coord k i),(division i z).choose_spec,smul_sub]

theorem quotient_exact (i : I) (z : ordinary k I) :
    coord k i • quotient k i z = z - wipe k i z := (division i z).choose_spec

def space (k : Type*) [Field k] (S : Finset I) (n : ℤ) : Submodule k (ordinary k I) where
  __ := good k S n
  smul_mem' := by
    intro t x hx
    have h : x ∈ good k S n := hx
    refine ⟨?_,?_⟩
    · rw [coeff_smul]
      simpa only [zero_add] using degree.scalar (parameter_wt t) h.1
    · intro i hi
      obtain ⟨c,w⟩ := h.2 i hi
      exact ⟨by rw [coeff_smul,map_smul,c,smul_zero],by rw [wipe_smul,w]⟩

def polyGood (k : Type*) [Field k] (S : Finset I) (n : ℤ) :
    AddSubgroup (k → ordinary k I) where
  carrier := {z | Poly z ∧ ∀ t, z t ∈ good k S n}
  zero_mem' := ⟨Poly.zero,fun _ => (good k S n).zero_mem⟩
  add_mem' := by
    rintro x y ⟨p,h⟩ ⟨q,g⟩
    exact ⟨p.add q,fun t => (good k S n).add_mem (h t) (g t)⟩
  neg_mem' := by
    rintro x ⟨p,h⟩
    exact ⟨p.neg,fun t => (good k S n).neg_mem (h t)⟩

variable {S : Finset I} {z : k → ordinary k I}

theorem poly_coefficient [Infinite k] (p : PolynomialModule k (ordinary k I))
    (h : sections k (ordinary k I) p ∈ polyGood k S n) (i : ℕ) :
    p i ∈ good k S n := coefficients (space k S n) p h.2 i

theorem poly_division {i : I} (hi : i ∉ S) (hz : z ∈ polyGood k S n) :
    ∃ u ∈ polyGood k S n, (fun t => coord k i • u t) = z - (fun t => wipe k i (z t)) := by
  refine ⟨fun t => quotient k i (z t),⟨Poly.left hz.1 (quotient k i),?_⟩,
    funext fun t => quotient_exact i (z t)⟩
  intro t
  apply good_divisor hi
  rw [quotient_exact]
  exact (good k S n).sub_mem (hz.2 t) (good_wipe i (hz.2 t))

#print axioms poly_coefficient
#print axioms poly_division
end Axis
end HigherReconstruction.Characteristic.K
