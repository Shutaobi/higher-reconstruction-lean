import HigherReconstruction.D5GeoTrace
import HigherReconstruction.D5GeoCechPositive
import Mathlib.LinearAlgebra.Pi

/-!
# Čech cochains of the dual bundle in local frames

The dualized charts are products of matrix duals over the corresponding
*chart* rings. They are not duals of the global sections over R.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Trace
universe u

structure Frame (R P : Type u) [CommRing R] [AddCommGroup P] [Module R P] where
  Slot : Type u
  A : Slot → Type u
  [ring : ∀ i, CommRing (A i)]
  [alg : ∀ i, Algebra R (A i)]
  size : Slot → ℕ
  chart : P ≃ₗ[R] ∀ i, Matrix (Fin (size i)) (Fin (size i)) (A i)

attribute [instance] Frame.ring Frame.alg

namespace Frame
variable {R P : Type u} [CommRing R] [AddCommGroup P] [Module R P] (F : Frame R P)

abbrev Fiber (i : F.Slot) := Matrix (Fin (F.size i)) (Fin (F.size i)) (F.A i)
abbrev Covectors := ∀ i : F.Slot, Module.Dual (F.A i) (F.Fiber i)

def trace : P ≃ₗ[R] F.Covectors :=
  F.chart.trans (LinearEquiv.piCongrRight fun i =>
    (self (I:=Fin (F.size i)) (R:=F.A i)).restrictScalars R)

theorem trace_apply (x : P) (i : F.Slot) (a : F.Fiber i) :
    F.trace x i a = Matrix.trace (a * F.chart x i) := rfl

end Frame

variable {R P Γ : Type u} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup Γ] [Module R Γ]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  (F : Frame R P) (G : ∀ n, Frame R (M n))
  (d₀ : P →ₗ[R] M 0) (d : ∀ n, M n →ₗ[R] M (n+1))

open Cech
def dualCoh := positive (M:=fun n => (G n).Covectors)
  (transport F.trace (G 0).trace d₀)
  (fun n => transport (G n).trace (G (n+1)).trace (d n))

theorem acyclic {i : Γ →ₗ[R] P} (h : Augmented i d₀ d) (n : ℕ) :
    Subsingleton (dualCoh F G d₀ d n) :=
  no_positive_after (N:=fun n => (G n).Covectors) h F.trace (fun n => (G n).trace) n

end Trace

end HigherReconstruction.D5Contact.Formal.Geometry
