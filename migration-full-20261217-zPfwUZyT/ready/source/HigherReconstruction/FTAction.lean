import HigherReconstruction.FTInclude
import HigherReconstruction.FTCompare
import HigherReconstruction.D5GeoClosedPoint

/-!
# The actual origin and disk ideals on the D₅ affine hypersurface
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] {c : K}


open Affine
variable {B : Type u} [Ring B] [Algebra (Base K) B] [Algebra (Surface c) B]

/-- Compatibility only on the distinguished parameter t is enough to compare ideals. -/
def TimeAction (c : K) (B : Type u) [Ring B] [Algebra (Base K) B]
    [Algebra (Surface c) B] : Prop :=
  algebraMap (Surface c) B (Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C (t : Base K))) =
    algebraMap (Base K) B t

theorem time_mem (c : K) : Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C (t : Base K)) ∈
    Affine.closed c :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨.t,rfl⟩)

theorem time_le (h : TimeAction c B) (r : Base K) (hr : r ∈ ideal K) :
    algebraMap (Base K) B r ∈ scalar (Affine.closed c) B := by
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [map_mul,←show _ = algebraMap (Base K) B t from h]
  apply Ideal.mul_mem_right
  rw [Algebra.algebraMap_eq_smul_one]
  exact scalar_smul (time_mem c) _

set_option maxHeartbeats 1200000 in
theorem compare_origin {D : Diagram (Weyl.diskArc c) B}
    (p : Presented D) (h : TimeAction c B) (proper : (1:B) ∉ scalar (Affine.closed c) B)
    (n : ℕ) :
    scalar (ideal K ^ n) B ≤ scalar (Affine.closed c ^ n) B ∧
    scalar (Affine.closed c ^ (13*n)) B ≤ scalar (ideal K ^ n) B :=
  ⟨action_powers (time_le h) n,affine_le_disk p (scalar_of_action (time_le h)) proper n⟩

set_option maxHeartbeats 1200000 in
#print axioms compare_origin
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

