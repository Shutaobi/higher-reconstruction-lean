import HigherReconstruction.D5GeoConvergent
import HigherReconstruction.D5GeoOrderedEvaluation

/-! # Choosing supported lifts with the prescribed linear terms -/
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

theorem pick_time {T : Space b} (h : T - algebraMap (Base K) (Space b) t ∈ depth b 2) :
    ∃ r : P K, r-τ K ∈ L K 2 ∧ toA b r=T := by
  obtain ⟨p,hp,hq⟩ := (mem_cut _ _ _ _).mp h
  refine ⟨p+τ K,by simpa using hp,?_⟩
  rw [map_add,τ,(toA b).commutes]
  exact eq_sub_iff_add_eq.mp hq

theorem pick_arrows {U : Edge → Space b} (h : Tangent b U) (j : Edge) :
    ∃ p : P K, p - arrow j ∈ L K 2 ∧ e (src j)*p = p ∧
      p*e (src (rev j)) = p ∧ toA b p = U j := by
  obtain ⟨v,hv,he⟩ := (mem_cut _ _ _ _).mp (h.2 j)
  let r := v + arrow j
  have e₀ : toA b r = U j := by
    rw [show r=v+arrow j from rfl,map_add]
    exact eq_sub_iff_add_eq.mp he
  refine ⟨e (src j)*r*e (src (rev j)),?_,?_,?_,?_⟩
  · have d : r-arrow j ∈ L K 2 := by simpa [r] using hv
    have q := (L K 2).mul_mem_right (e (src (rev j))) ((L K 2).mul_mem_left (e (src j)) d)
    rwa [mul_sub,sub_mul,left_arrow,if_pos rfl,right_arrow,if_pos rfl] at q
  · rw [← mul_assoc,← mul_assoc,orthogonal,if_pos rfl]
  · rw [mul_assoc,orthogonal,if_pos rfl]
  · rw [map_mul,map_mul,e₀]
    change vertex b (src j) * U j * vertex b (src (rev j)) = U j
    rw [(h.1 j).1,(h.1 j).2]

theorem pick {T : Space b} {U : Edge → Space b}
    (ht : T - algebraMap (Base K) (Space b) t ∈ depth b 2) (hu : Tangent b U) :
    ∃ C : Change K, toA b C.T = T ∧ ∀ j, toA b (C.U j)=U j := by
  obtain ⟨r,hr,he⟩ := pick_time ht
  choose p hp using pick_arrows hu
  exact ⟨⟨r,p,hr,fun j => (hp j).1,fun j => (hp j).2.1,fun j => (hp j).2.2.1⟩,
    he,fun j => (hp j).2.2.2⟩


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
