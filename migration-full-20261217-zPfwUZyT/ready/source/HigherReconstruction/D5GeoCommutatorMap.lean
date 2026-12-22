import HigherReconstruction.D5GeoProjector
import HigherReconstruction.D5GeoPathSplit

/-!
# Closedness of the arrow-commutator image

The summation variables are eight free completed path series. Their
projections are cornered inside A_b itself. Arbitrary linear maps need
not have closed range here; the proof supplies filtration preservation.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Diagram
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)

def ad (a : Edge) : S →ₗ[R] S where
  toFun x := bracket (D.X a) x
  map_add' _ _ := by simp only [bracket,mul_add,add_mul]; abel
  map_smul' _ _ := by simp only [bracket,smul_sub,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

def operator (p : Edge → S) := ∑ a, bracket (D.X a) (p a)

end Diagram

variable {R : Type*} [CommRing R] (I : Ideal R) (b : Weyl.Vec R)

def adMap : (Edge → Paths R) →ₗ[R] A I b :=
  ∑ a : Edge, ((diagram I b).ad a).comp (((diagram I b).coeffBlock a).comp
    ((π I b).toLinearMap.comp (LinearMap.proj a)))

theorem ad_apply (p : Edge → Paths R) :
    adMap I b p = (diagram I b).operator (fun a => (diagram I b).coeffBlock a (π I b (p a))) := by
  rw [adMap,LinearMap.sum_apply];rfl

theorem singleton_mem (a : Edge) (x : A I b) :
    (diagram I b).proj (bracket ((diagram I b).X a) x) ∈ LinearMap.range (adMap I b) := by
  obtain ⟨y,rfl⟩ := surj I b x
  refine ⟨fun j => if j=a then y else 0,?_⟩
  rw [ad_apply,Diagram.operator,Finset.sum_eq_single a,if_pos rfl,(diagram I b).proj_bracket]
  · intro j _ h
    rw [if_neg h,map_zero,map_zero,bracket,mul_zero,zero_mul,sub_zero]
  · simp

theorem proj_cut {n : ℕ} {x : A I b} (hx : x ∈ cut I b n) :
    (diagram I b).proj x ∈ cut I b n := by
  rw [(diagram I b).proj_apply]
  exact Submodule.sum_mem _ fun _ _ => in_cut_right (in_cut_left _ hx) _

theorem coeff_cut (a : Edge) {n : ℕ} {x : A I b} (hx : x ∈ cut I b n) :
    (diagram I b).coeffBlock a x ∈ cut I b n :=
  in_cut_right (in_cut_left ((diagram I b).E (src (rev a))) hx) ((diagram I b).E (src a))

theorem ad_filtered (n : ℕ) (p : Edge → Paths R) (hp : ∀ a, p a ∈ level I n) :
    adMap I b p ∈ cut I b n := by
  rw [ad_apply,Diagram.operator]
  refine Submodule.sum_mem _ fun a _ => ?_
  have h : π I b (p a) ∈ cut I b n := (mem_cut _ _ _ _).mpr ⟨_,hp a,rfl⟩
  exact (cut I b n).sub_mem (in_cut_left _ (coeff_cut I b a h)) (in_cut_right (coeff_cut I b a h) _)

namespace Disk
open GenericDoubleRoot

theorem closed_ad {K : Type*} [Field K] (a : Weyl.Vec (Base K)) (y : A (ideal K) a)
    (ap : ∀ n, y ∈ LinearMap.range (adMap (ideal K) a) ⊔ cut (ideal K) a n) :
    y ∈ LinearMap.range (adMap (ideal K) a) := by
  refine closed_map Edge a _ (ad_filtered (ideal K) a) y fun n => ?_
  obtain ⟨w,⟨p,rfl⟩,z,hz,h⟩ := Submodule.mem_sup.mp (ap n)
  refine ⟨p,?_⟩
  rw [← h,sub_add_cancel_left]
  exact (cut _ _ _).neg_mem hz

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
