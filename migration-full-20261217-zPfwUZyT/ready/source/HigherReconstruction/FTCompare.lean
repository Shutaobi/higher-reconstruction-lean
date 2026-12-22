import HigherReconstruction.FTCentral
import HigherReconstruction.FSMatch

/-!
# Cofinality of the affine fibre ideal and the disk parameter on the ordinary presentation
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K] {c : K}


variable {B S : Type u} [Ring B] [CommRing S] [Algebra S B] [Algebra (Base K) B]
    {D : Diagram (Weyl.diskArc c) B} {L : Ideal S}
    (p : Presented D)
    (ti : scalar (ideal K) B ≤ scalar L B)
    (proper : (1:B) ∉ scalar L B)

include ti proper

theorem high_power (n : ℕ) {s : S} (hs : s ∈ L^n) :
    p.toSeries (ideal K) (algebraMap S B s) ∈ cut (ideal K) (Weyl.diskArc c) n := by
  induction n generalizing s with
  | zero => exact in_cut_zero _
  | succ n ih =>
    rw [pow_succ] at hs
    refine Submodule.smul_induction_on hs ?_ ?_
    · intro a ha b hb
      rw [smul_eq_mul,map_mul,map_mul]
      exact in_cut_mul (ih ha) (image_high p ti proper hb)
    · intro a b ha hb
      rw [map_add,map_add]
      exact (cut _ _ _).add_mem ha hb

theorem high_ideal (n : ℕ) {x : B} (hx : x ∈ scalar (L^n) B) :
    p.toSeries (ideal K) x ∈ cut (ideal K) (Weyl.diskArc c) n := by
  rw [mem_scalar] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b _
    rw [Algebra.smul_def,map_mul]
    exact in_cut_right (high_power p ti proper n ha) _
  · intro a b ha hb
    rw [map_add]
    exact (cut _ _ _).add_mem ha hb

include p in
theorem affine_le_disk (n : ℕ) :
    scalar (L^(13*n)) B ≤ scalar (ideal K ^ n) B := by
  intro x hx
  apply (p.reflects (low_arc c) n x).mp
  exact cut_le (low_arc c) n (high_ideal p ti proper _ hx)

#print axioms affine_le_disk
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

