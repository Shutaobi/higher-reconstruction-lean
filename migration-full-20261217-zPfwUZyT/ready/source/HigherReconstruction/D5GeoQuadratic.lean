import HigherReconstruction.D5GeoPerturbed

/-! # The two-sided arrow change and the sign of its quadratic error -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

open Edge
variable {S : Type*} [Ring S]

def correctionTerm (p : Edge → S) (j : Edge) : S :=
  if Disk.orientation j then -(p (rev j)) else p (rev j)

def adjust (U p : Edge → S) := U + correctionTerm p

def quadratic (p : Edge → S) := oriented (fun j => bracket (p (rev j)) (p j))

theorem corrected_pair (u v x y : S) :
    bracket (u-y) (v+x) = bracket u v + (bracket u x + bracket v y) - bracket y x := by
  simp only [bracket,sub_mul,mul_sub,add_mul,mul_add]
  abel

theorem corrected_moment (U p : Edge → S) :
    moment (adjust U p) = moment U + flux U p - quadratic p := by
  rw [flux,all_edges]
  simp only [moment,adjust,Pi.add_apply,correctionTerm,oriented,quadratic,
    Disk.orientation,rev,if_true,Bool.false_eq_true,if_false,← sub_eq_add_neg,corrected_pair]
  abel

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K] {a : Weyl.Vec (Base K)} {U p : Edge → Space a}

theorem back_change (h : Back a p) : Forward a (correctionTerm p) := by
  intro j
  obtain ⟨l,r⟩ := h (rev j)
  rw [rev_rev] at l
  simp only [correctionTerm]
  split <;> simp [l,r]

theorem deep_change {m : ℕ} (h : Deep a m p) : Deep a m (correctionTerm p) := by
  intro j
  rw [correctionTerm]
  split
  · exact Submodule.neg_mem _ (h _)
  · exact h _

theorem change_tangent (hu : Tangent a U) (hb : Back a p) {m : ℕ} (hm : 2 ≤ m)
    (hp : Deep a m p) : Tangent a (adjust U p) := by
  refine ⟨?_,?_⟩
  · intro j
    have g := back_change hb
    simp only [adjust,Pi.add_apply,mul_add,add_mul,(hu.1 j).1,(hu.1 j).2,
      (g j).1,(g j).2,and_self]
  · intro j
    rw [adjust,Pi.sub_apply,Pi.add_apply,add_sub_right_comm]
    exact (depth a 2).add_mem (hu.2 j) (antitone _ _ hm (deep_change hp j))

theorem back_diagonal (hb : Back a p) (j : Edge) :
    (stdD a).proj (p (rev j)*p j) = p (rev j)*p j := by
  have l := (hb (rev j)).1
  rw [rev_rev] at l
  have ll : (stdD a).E (src j)*p (rev j) = p (rev j) := l
  have rr : p j * (stdD a).E (src j) = p j := (hb j).2
  rw [Diagram.proj_at _ (src j) _ (by rw [← mul_assoc,ll]),mul_assoc,rr]

theorem back_bracket (hb : Back a p) (j : Edge) :
    (stdD a).proj (bracket (p (rev j)) (p j)) = bracket (p (rev j)) (p j) := by
  have h := back_diagonal hb (rev j)
  rw [rev_rev] at h
  rw [bracket,map_sub,h,back_diagonal hb]


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
