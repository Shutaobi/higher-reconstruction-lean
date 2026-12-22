import HigherReconstruction.HHBarCharHExtUnaryPowers
import HigherReconstruction.HHBarCharHExtUnaryFormula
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false
variable [CharZero k]

theorem exact_power (a m : ℕ) (h : a ≤ m) : exactX k I m ≤ powers k (Exterior k I) a := by
  induction a generalizing m with
  | zero => rw [powers];exact le_top
  | succ a ih =>
    intro x hx
    suffices v : ∀ r : Periodic k, r • x ∈ powers k (Exterior k I) (a+1) by
      simpa only [one_smul] using v 1
    refine exact_induction (fun y => ∀ r : Periodic k, r • y ∈ powers k (Exterior k I) (a+1))
      hx ?_ ?_ ?_ ?_
    · intro w e r
      cases w with
      | nil => simp only [List.length_nil] at e;omega
      | cons i w =>
        rw [List.length_cons] at e
        rw [wedge_cons,← smul_mul_assoc]
        exact left_power (a:=a)
          ((wedge_nil_iff _).mpr (by rw [map_smul,theta,aug_ι,smul_zero]))
          (ih w.length (by omega) (in_exact w))
    · intro r;rw [smul_zero];exact Submodule.zero_mem _
    · intro y z hy hz r;rw [smul_add];exact Submodule.add_mem _ (hy r) (hz r)
    · intro r y hy s;rw [smul_smul];exact hy _

theorem even_adic (a : ℕ) : powers k (Exterior k I) a = (evenLayers k I).tail a :=
  (evenLayers k I).power_eq (fun _ => from_positive) exact_power a

theorem even_nil {x : Exterior k I} : IsNilpotent x ↔ x ∈ (evenLayers k I).tail 1 :=
  ⟨from_positive,(evenLayers k I).shut (Fintype.card I) (fun e h => outside h e)⟩

theorem even_second : Intrinsic.square k (Exterior k I) = (evenLayers k I).tail 2 := by
  rw [← (evenLayers k I).two_eq (fun _ => even_nil.mp) (fun _ => even_nil.mpr),even_adic]

open Clifford
theorem lift_power (T : Exterior k I →ₗ[k] Clifford k I)
    (g : ∀ x y, T (x*y) = base x * T y) {x : Exterior k I}
    (hx : x ∈ powers k (Exterior k I) a) : T x ∈ powers k (Clifford k I) a := by
  induction a generalizing x with
  | zero => rw [powers];exact Submodule.mem_top
  | succ a ih =>
    refine (show powers k (Exterior k I) (a+1) ≤
        (powers k (Clifford k I) (a+1)).comap T from ?_) hx
    rw [powers]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,hu,hv,rfl⟩
    change T (u*v) ∈ powers k (Clifford k I) (a+1)
    rw [g]
    exact left_power (a:=a) (left_nil hu) (ih hv)

theorem exact_powerC (a m : ℕ) (h : a ≤ m) : exactC k I m ≤ powers k (Clifford k I) a := by
  intro x hx
  rw [← add_components x]
  refine Submodule.add_mem _ (lift_power liftL (fun u v => map_mul Clifford.base u v)
    (exact_power a m h hx.1)) (lift_power liftR ?_ (exact_power a m h hx.2))
  intro u v
  rw [liftR_eq,liftR_eq,map_mul,mul_assoc]

theorem odd_adic (a : ℕ) : powers k (Clifford k I) a = (oddLayers k I).tail a :=
  (oddLayers k I).power_eq (fun _ => positiveC) exact_powerC a

theorem odd_nil {x : Clifford k I} : IsNilpotent x ↔ x ∈ (oddLayers k I).tail 1 := by
  refine ⟨positiveC,(oddLayers k I).shut (Fintype.card I) ?_⟩
  intro n y e h
  exact Clifford.ext (outside h.1 e) (outside h.2 e)

theorem odd_second : Intrinsic.square k (Clifford k I) = (oddLayers k I).tail 2 := by
  rw [←(oddLayers k I).two_eq (fun _ => odd_nil.mp) (fun _ => odd_nil.mpr),odd_adic]

#print axioms even_adic
#print axioms odd_adic
#print axioms even_second
#print axioms odd_second
end Unary
end HExt
end HigherReconstruction.Characteristic.K
