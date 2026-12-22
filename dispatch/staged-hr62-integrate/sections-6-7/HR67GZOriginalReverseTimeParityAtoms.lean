import HigherReconstruction.HR67GZOriginalReverseTimeParity

/-! The sign involution on the literal Ginzburg coefficient product
acts on its genuine generator atoms and commutes with the already
defined cohomological Koszul sign. No differential is changed here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

theorem originalReverseTimeParity_atom (i : I) (w : List (Letter I J)) :
    originalReverseTimeParity q (atom (k:=k) (q:=PCDual.GZ.gamma q) i w) =
      originalReverseTimeWordSign (k:=k) w • atom (q:=PCDual.GZ.gamma q) i w := by
  funext p
  change originalReverseTimeWordSign (k:=k) p.arrows *
      (if p.start = i ∧ p.arrows = w then 1 else 0) =
    originalReverseTimeWordSign (k:=k) w * (if p.start = i ∧ p.arrows = w then 1 else 0)
  by_cases h : p.start = i ∧ p.arrows = w
  · have hs := congrArg (originalReverseTimeWordSign (k:=k)) h.2
    rw [hs]
  · simp only [if_neg h, mul_zero]

theorem originalReverseTimeParity_forward_atom (a : J) :
    originalReverseTimeParity q
        (atom (k:=k) (q:=PCDual.GZ.gamma q) (q.src a) [PCDual.GZ.original a]) =
      atom (q:=PCDual.GZ.gamma q) (q.src a) [PCDual.GZ.original a] := by
  have hs : originalReverseTimeWordSign (k:=k) [PCDual.GZ.original (I:=I) a] = 1 := by
    change (-1 : k) ^ 0 = 1
    exact pow_zero _
  rw [originalReverseTimeParity_atom, hs, one_smul]

theorem originalReverseTimeParity_reverse_atom (a : J) :
    originalReverseTimeParity q
        (atom (k:=k) (q:=PCDual.GZ.gamma q) (q.dst a) [PCDual.GZ.reverse a]) =
      -atom (q:=PCDual.GZ.gamma q) (q.dst a) [PCDual.GZ.reverse a] := by
  have hs : originalReverseTimeWordSign (k:=k) [PCDual.GZ.reverse (I:=I) a] = -1 := by
    change (-1 : k) ^ 1 = -1
    exact pow_one _
  rw [originalReverseTimeParity_atom, hs, neg_one_smul]

theorem originalReverseTimeParity_time_atom (i : I) :
    originalReverseTimeParity q
        (atom (k:=k) (q:=PCDual.GZ.gamma q) i [PCDual.GZ.time i]) =
      -atom (q:=PCDual.GZ.gamma q) i [PCDual.GZ.time i] := by
  have hs : originalReverseTimeWordSign (k:=k) [PCDual.GZ.time (J:=J) i] = -1 := by
    change (-1 : k) ^ 1 = -1
    exact pow_one _
  rw [originalReverseTimeParity_atom, hs, neg_one_smul]

theorem originalReverseTimeParity_signed (x : (PCDual.GZ.gamma q).Path → k) :
    originalReverseTimeParity q (signed x) = signed (originalReverseTimeParity q x) := by
  funext p
  simp only [originalReverseTimeParity_apply, signed]
  exact mul_left_comm _ _ _

theorem originalReverseTimeParity_homogeneous (n : ℤ) (x : (PCDual.GZ.gamma q).Path → k)
    (hx : homogeneous n x) : homogeneous n (originalReverseTimeParity q x) := by
  intro p hp
  rw [originalReverseTimeParity_apply, hx p hp, mul_zero]

#print axioms originalReverseTimeParity_atom
#print axioms originalReverseTimeParity_forward_atom
#print axioms originalReverseTimeParity_reverse_atom
#print axioms originalReverseTimeParity_time_atom
#print axioms originalReverseTimeParity_signed
#print axioms originalReverseTimeParity_homogeneous
end HigherReconstruction.PCDual.GZ.Literal
end
