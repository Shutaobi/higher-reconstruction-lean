import HigherReconstruction.D5GeoOrderedScalars

/-!
# Existence and uniqueness of formal evaluation at a small central element

No continuity of the substituting ring homomorphism is postulated.
The recursion f = c + t g and separation of the target establish uniqueness.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered


variable {b : Weyl.Vec (Base K)}

def AtTime (T : Z b) (f : Base K →+* Z b) : Prop :=
  f.comp PowerSeries.C = coeffsK b ∧ f t = T

def TangentTime (T : Z b) : Prop :=
  (T : Space b) - algebraMap (Base K) (Space b) t ∈ depth b 2

theorem TangentTime.one {T : Z b} (h : TangentTime T) : (T : Space b) ∈ depth b 1 := by
  have g : algebraMap (Base K) (Space b) t ∈ depth b 1 := by
    exact (mem_cut _ _ _ _).mpr ⟨_,τ_small,(toA b).commutes t⟩
  simpa using (depth b 1).add_mem (antitone _ _ (by decide : 1 ≤ 2) h) g

theorem AtTime.expand {T : Z b} {f : Base K →+* Z b} (h : AtTime T f) (r : Base K) :
    f r = coeffsK b (PowerSeries.constantCoeff r) + T * f (shiftDown r) := by
  have e := congrArg f (up_down r)
  rw [map_add,map_mul,h.2,← RingHom.comp_apply,h.1] at e
  exact e.symm

theorem AtTime.unique {T : Z b} (ht : TangentTime T) {f g : Base K →+* Z b}
    (hf : AtTime T f) (hg : AtTime T g) : f=g := by
  apply RingHom.ext
  intro r
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply closed_zero
  intro n
  induction n generalizing r with
  | zero => exact in_cut_zero _
  | succ n ih =>
    rw [hf.expand r,hg.expand r,Subalgebra.coe_add,Subalgebra.coe_add,
      Subalgebra.coe_mul,Subalgebra.coe_mul,add_sub_add_left_eq_sub,← mul_sub]
    exact in_cut_prod ht.one (ih (shiftDown r)) (Nat.add_comm 1 n)

theorem Change.atTime (C : Change K) {T : Z b} (e : toA b C.T = (T:Space b)) :
    ∃ hc : C.Central b, AtTime T (C.substitute b hc) := by
  have h : C.Central b := by
    intro z;rw [e];exact Subalgebra.mem_center_iff.mp T.property z
  exact ⟨h,C.substitute_fixed b h,Subtype.ext ((C.substitute_time b h).trans e)⟩

theorem substitution_exists {T : Z b} (ht : TangentTime T) :
    ∃! f : Base K →+* Z b, AtTime T f := by
  obtain ⟨C,e,_⟩ := pick ht (tangent_standard b)
  obtain ⟨hc,hf⟩ := C.atTime e
  exact ⟨_,hf,fun _ g => AtTime.unique ht g hf⟩


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
