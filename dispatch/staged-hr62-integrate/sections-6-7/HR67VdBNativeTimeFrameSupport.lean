import HigherReconstruction.HR67VdBOriginalCompletedTimeBlock
import HigherReconstruction.HR67VdBSplitVertexIdempotents

/-! Support and primitive labels of the genuine completed ℓz map. This
reads the time coordinate on the whole original native path product;
it does not depend on a concurrent coevaluation calculation. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg Literal
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

theorem vdBOriginalCompletedTimeMap_coeff (s : I → k) (p : (PCDual.GZ.gamma q).Path) :
    vdBOriginalCompletedTimeMap q s p =
      if p.arrows = [PCDual.GZ.time p.start] then s p.start else 0 := by
  obtain ⟨i,w,hw⟩ := p
  cases w with
  | nil =>
      change 0 = (if ([] : List (Letter I J)) = [PCDual.GZ.time i] then s i else 0)
      simp
  | cons a t =>
      cases t with
      | nil =>
          cases a with
          | inl a =>
              change 0 = (if [Sum.inl a] = [PCDual.GZ.time i] then s i else 0)
              simp [PCDual.GZ.time]
          | inr j =>
              have hj : j = i := hw.1
              subst j
              change s i = (if [PCDual.GZ.time i] = [PCDual.GZ.time i] then s i else 0)
              exact (if_pos rfl).symm
      | cons b t =>
          change 0 = (if a :: b :: t = [PCDual.GZ.time i] then s i else 0)
          simp

theorem vdBOriginalCompletedTimeMap_degree (s : I → k) :
    homogeneous (-2) (vdBOriginalCompletedTimeMap q s) := by
  intro p hp
  rw [vdBOriginalCompletedTimeMap_coeff]
  apply if_neg
  intro hw
  apply hp
  change -(CompletedPathProduct.wordDegree (PCDual.GZ.gamma q) p.arrows : ℤ) = -2
  exact congrArg (fun w : List (Letter I J) =>
    -(CompletedPathProduct.wordDegree (PCDual.GZ.gamma q) w : ℤ)) hw

theorem vdBOriginalCompletedTimeMap_mark (i : I) :
    vdBOriginalCompletedTimeMap q (vdBSplitVertex k i) =
      Literal.atom (q:=PCDual.GZ.gamma q) i [PCDual.GZ.time i] := by
  funext p
  rw [vdBOriginalCompletedTimeMap_coeff]
  by_cases hw : p.arrows = [PCDual.GZ.time p.start]
  · rw [if_pos hw]
    change (Pi.single i (1 : k) : I → k) p.start =
      (if p.start = i ∧ p.arrows = [PCDual.GZ.time i] then 1 else 0)
    by_cases hi : p.start = i
    · have hti : p.arrows = [PCDual.GZ.time i] :=
        hw.trans (congrArg (fun j : I => [PCDual.GZ.time (J:=J) j]) hi)
      rw [if_pos ⟨hi,hti⟩, hi, Pi.single_eq_same]
    · simp [hi]
  · rw [if_neg hw]
    have h' : ¬(p.start = i ∧ p.arrows = [PCDual.GZ.time i]) := by
      intro h
      exact hw (h.2.trans (congrArg (fun j : I => [PCDual.GZ.time (J:=J) j]) h.1.symm))
    rw [Literal.atom, if_neg h']

#print axioms vdBOriginalCompletedTimeMap_coeff
#print axioms vdBOriginalCompletedTimeMap_degree
#print axioms vdBOriginalCompletedTimeMap_mark
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
