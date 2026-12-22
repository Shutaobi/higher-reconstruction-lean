import HigherReconstruction.D5GeoDiskShift
import HigherReconstruction.D5GeoOddSlots

/-!
For any ordinary D₅ surface presentation and its MOV input, the two
rank comparisons, AR duality and the cochain realization imply existence
of a *single* lift which is both invertible in its corner and generates
the full odd lattice. No freeness of the even algebra is asserted.
-/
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

open Transfer
variable {c : K} {P W W' : Type u} [Ring P] [Algebra K P]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {D : Diagram (0 : Weyl.Vec K) P} {X : Fold K (Quot c) W} {Y : Fold K P W'}
    {ρ : Fold.Special X Y}

attribute [local instance] disk_finite fibre

theorem detect_units (p : Presented D) (d : ρ.Realizes (parameter c))
    (a : Quot c) (ha : IsUnit (ρ.f a)) : IsUnit a := by
  apply unit_of_special ρ.f (even_onto p d) _ a ha
  intro x
  rw [d.ker_even]
  exact exists_congr fun y => by rw [parameter_apply]

theorem generator_with_rank (p : Presented D) (hilb : MOV.Hilbert D)
    (d : ρ.Realizes (parameter c)) (row : Odd.Row K (second c))
    (rank : Fintype.card (build (separated c)).I ≤ 49)
    (h : W'ˣ) (odd : h.val ∈ Y.B) (ar : Odd.Dual X) :
    ∃ w : W, Nonempty (OddUnit X (second c) w) ∧
      X.B = X.sandwiches w ∧ Module.finrank K ((X.sandwiches w).map ρ.r.toLinearMap)=49 := by
  obtain ⟨w,wo,sw,⟨g⟩,hw⟩ := shift_and_image p hilb d row h odd
  refine ⟨w,Fold.lift_unit (second_square c) (detect_units p d) wo sw g,le_antisymm ?_ (Fold.inside wo),hw⟩
  exact ar.generate (separated c) d wo (by rwa [hw])

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
