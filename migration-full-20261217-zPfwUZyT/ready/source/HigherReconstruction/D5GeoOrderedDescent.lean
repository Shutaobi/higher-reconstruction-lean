import HigherReconstruction.D5GeoOrderedEvaluation

/-! # Continuous, strictly surjective maps of completed moment quotients -/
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

namespace Change
variable (C : Change K) (a b : Weyl.Vec (Base K))
  (hc : C.Central b) (hr : C.evaluate b hc (defect a) = 0)

include hr in
theorem rel_zero (z : P K) (hz : z ∈ rel a) : C.evaluate b hc z = 0 := by
  change z ∈ TwoSidedIdeal.span ({defect a} : Set (P K)) at hz
  induction hz using TwoSidedIdeal.span_induction with
  | mem x h => obtain rfl : x = defect a := h; exact hr
  | zero => exact map_zero _
  | add _ _ _ _ h g => rw [(C.evaluate b hc).map_add,h,g,zero_add]
  | neg _ _ h => rw [(C.evaluate b hc).map_neg,h,neg_zero]
  | left_absorb _ _ _ h => rw [(C.evaluate b hc).map_mul,h,mul_zero]
  | right_absorb _ _ _ h => rw [(C.evaluate b hc).map_mul,h,zero_mul]

include hr in
theorem closed_zero_eval (z : P K) (hz : z ∈ closed (ideal K) a) :
    C.evaluate b hc z = 0 := by
  apply closed_zero
  intro n
  obtain ⟨p,hp,d⟩ := (mem_closed _ _ _).mp hz n
  refine (mem_cut _ _ _ _).mpr ⟨_,C.filtered d,?_⟩
  change C.evaluate b hc (z-p) = _
  rw [(C.evaluate b hc).map_sub,C.rel_zero a b hc hr p hp,sub_zero]

def descend : Space a →+* Space b :=
  Ideal.Quotient.lift _ (C.evaluate b hc) (C.closed_zero_eval a b hc hr)

theorem descended (p : P K) :
    C.descend a b hc hr (toA a p) = toA b (C.action p) := rfl

theorem descend_surj : Function.Surjective (C.descend a b hc hr) := by
  intro y
  obtain ⟨p,rfl⟩ := surj (ideal K) b y
  obtain ⟨q,rfl⟩ := C.surjective p
  exact ⟨toA a q,rfl⟩

theorem descend_forward {n : ℕ} {y : Space a} (h : y ∈ depth a n) :
    C.descend a b hc hr y ∈ depth b n := by
  obtain ⟨p,hp,rfl⟩ := (mem_cut _ _ _ _).mp h
  exact (mem_cut _ _ _ _).mpr ⟨_,C.filtered hp,rfl⟩

theorem descend_strict {n : ℕ} {y : Space b} (h : y ∈ depth b n) :
    ∃ x ∈ depth a n, C.descend a b hc hr x=y := by
  obtain ⟨p,hp,rfl⟩ := (mem_cut _ _ _ _).mp h
  obtain ⟨q,rfl⟩ := C.surjective p
  exact ⟨_,(mem_cut _ _ _ _).mpr ⟨_,C.reflects hp,rfl⟩,rfl⟩

theorem descend_vtx (i : V) :
    C.descend a b hc hr (vertex a i) = vertex b i := by
  change C.descend a b hc hr (toA a (e i)) = _
  rw [descended,action_vertex]
  rfl

theorem descend_arr (j : Edge) :
    C.descend a b hc hr (standard a j) = toA b (C.U j) := by
  change C.descend a b hc hr (toA a (arrow j)) = _
  rw [descended,action_arrow]

theorem descend_scalar (k : K) (x : Space a) :
    C.descend a b hc hr (PowerSeries.C k • x) = PowerSeries.C k • C.descend a b hc hr x := by
  obtain ⟨p,rfl⟩ := surj (ideal K) a x
  change C.descend a b hc hr (PowerSeries.C k • toA a p) = _
  rw [← map_smul,descended,action_smul,map_smul]
  rfl

theorem descend_time :
    C.descend a b hc hr (algebraMap (Base K) (Space a) t) = toA b C.T := by
  rw [← (toA a).commutes,descended,← C.action_time]
  rfl

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
