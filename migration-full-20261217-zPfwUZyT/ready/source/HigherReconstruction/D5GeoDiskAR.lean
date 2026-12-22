import HigherReconstruction.D5GeoDiskMixed
import HigherReconstruction.D5GeoFoldFrame
import HigherReconstruction.D5GeoClosedFibre

/-! §8.3 duality with the concrete parameter of the closed path algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

theorem separated (c : K) : Separated K (Quot c) := by
  intro a h
  apply closed_zero (ideal K) (Weyl.diskArc c)
  intro n
  obtain ⟨b,rfl⟩ := h n
  have ht : (PowerSeries.X : Base K) ∈ ideal K := Ideal.subset_span (Set.mem_singleton _)
  exact in_cut_scalar (Ideal.pow_mem_pow ht n) b

theorem fibre (c : K) [Module.Finite (Base K) (Quot c)] :
    Module.Finite K (Quot c ⧸ atX K (Quot c)) := Odd.fibre_finite K (Quot c)

attribute [local instance] fibre
variable {c d : K} {W W' : Type u} [Ring W] [Ring W'] [Algebra K W] [Algebra K W']
  {X : Fold K (Quot c) W} {Y : Fold K (Quot d) W'}
  [Module.Finite (Base K) (Quot c)] [Module.Finite (Base K) (Quot d)]
  {C : ResidueDual.Chart K (Red K (Quot c))} {D : ResidueDual.Chart K (Red K (Quot d))}
  (f : ResidueDual.Chart.Duality (build (separated c)) C X.actions)
  (g : ResidueDual.Chart.Duality (build (separated d)) D Y.actions)

def dual : Odd.Dual X := Odd.Dual.fromAR (separated c) C f

def frame : X.B ≃ₗ[K] (Quot c →ₗ[Base K] Base K) :=
  (dual f).frame (separated c)

theorem frame_actions (a b : Quot c) (x : X.B) (y : Quot c) :
    frame f (X.D b (X.L a x)) y = frame f x (b*y*a) := by
  unfold frame
  rw [Odd.Dual.frame_right,Odd.Dual.frame_left]

variable [CharZero K]

def from_dualities : EvenChange X Y (compare c d).iso := mixed (dual f) (dual g)

theorem all_mixed (a b : Quot c) (x : W) :
    (from_dualities f g).ψ (X.i a * x * X.i b) =
    Y.i ((compare c d).iso a) * (from_dualities f g).ψ x * Y.i ((compare c d).iso b) :=
  mixed_multiplication (dual f) (dual g) a b x

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
