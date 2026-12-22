import HigherReconstruction.HHBarCharHExtUnaryEigen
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

def wedge (k : Type*) [Field k] (w : List I) : Exterior k I := (w.map (theta k)).prod

theorem wedge_cons (i : I) (w : List I) : wedge k (i::w) = theta k i * wedge k w := rfl

theorem wedge_append (w v : List I) : wedge k (w++v) = wedge k w * wedge k v := by
  simp [wedge]

theorem reg_wedge (w : List I) : reg k I (wedge k w) = Point.mono (dual k I) w := by
  induction w with
  | nil => exact map_one (reg k I)
  | cons i w ih => rw [wedge_cons,map_mul,reg_theta,ih];rfl

def exactX (k I : Type*) [Field k] [DecidableEq I] (n : ℕ) : Submodule k (Exterior k I) :=
  (Submodule.span (Periodic k) {z | ∃ w : List I, w.length = n ∧ wedge k w = z}).restrictScalars k

theorem in_exact (w : List I) : wedge k w ∈ exactX k I w.length :=
  Submodule.subset_span (R:=Periodic k) ⟨w,rfl,rfl⟩

theorem letter_exact (i : I) : theta k i ∈ exactX k I 1 := by
  have r := in_exact (k:=k) [i]
  simpa only [wedge,List.map_singleton,List.prod_singleton,List.length_singleton] using r

theorem over (r : Periodic k) {x : Exterior k I} (h : x ∈ exactX k I a) : r • x ∈ exactX k I a :=
  Submodule.smul_mem (Submodule.span (Periodic k) {z | ∃ w : List I,
    w.length = a ∧ wedge k w = z}) r h

theorem scalars (r : Periodic k) : algebraMap (Periodic k) (Exterior k I) r ∈ exactX k I 0 := by
  have t : (1:Exterior k I) ∈ exactX k I 0 := in_exact []
  simpa only [Algebra.smul_def,mul_one] using over r t

theorem exact_induction (T : Exterior k I → Prop) {x : Exterior k I} (h : x ∈ exactX k I a)
    (u : ∀ w : List I, w.length=a → T (wedge k w)) (o : T 0)
    (g : ∀ x y, T x → T y → T (x+y)) (s : ∀ (r : Periodic k) x, T x → T (r • x)) :
    T x := by
  change x ∈ Submodule.span (Periodic k) {z | ∃ w : List I, w.length = a ∧ wedge k w = z} at h
  refine Submodule.span_induction (p:=fun z _ => T z) ?_ o (fun a b _ _ => g a b)
    (fun r x _ => s r x) h
  rintro _ ⟨w,e,rfl⟩
  exact u w e

theorem exact_mul {x y : Exterior k I} (hx : x ∈ exactX k I a) (hy : y ∈ exactX k I b) :
    x*y ∈ exactX k I (a+b) := by
  refine exact_induction (fun u => u*y ∈ exactX k I (a+b)) hx ?_ ?_ ?_ ?_
  · intro w ew
    refine exact_induction (fun v => wedge k w*v ∈ exactX k I (a+b)) hy ?_ ?_ ?_ ?_
    · intro l el;rw [←wedge_append,←ew,←el,←List.length_append]; exact in_exact _
    · dsimp only;rw [mul_zero];exact Submodule.zero_mem _
    · intro r s h g;rw [mul_add];exact Submodule.add_mem _ h g
    · intro r z h;rw [mul_smul_comm]; exact over r h
  · dsimp only;rw [zero_mul];exact Submodule.zero_mem _
  · intro r s h g;rw [add_mul];exact Submodule.add_mem _ h g
  · intro r z h;rw [smul_mul_assoc];exact over r h

theorem exact_length {x : Exterior k I} (hx : x ∈ exactX k I a) : lengthAt a x := by
  refine exact_induction (lengthAt a) hx ?_ ?_ (fun _ _ => lengthAt.add)
    (fun r _ h => h.smul r)
  · intro w ew;rw [lengthAt,reg_wedge];exact Point.mono_mem _ _ ew.ge
  · rw [lengthAt,map_zero];exact Submodule.zero_mem _

#print axioms exact_mul
#print axioms exact_length
end Unary
end HExt
end HigherReconstruction.Characteristic.K
