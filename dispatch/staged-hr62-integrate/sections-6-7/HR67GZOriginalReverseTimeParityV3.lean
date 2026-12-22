import HigherReconstruction.GZLiteralAtoms

/-! The sign on the same native word coefficients counts reverse and
time letters once each. This is not the parity of cohomological degree.
Only the finite word cuts and the unaltered literal product are used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedGinzburg
open CompletedPathProduct (sumCuts sumCuts_mul_left sumCuts_congr)
open scoped Classical

universe u
variable {k I J : Type u} [Field k]

def originalReverseTimeLetterCount : Letter I J → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 1

theorem originalReverseTimeLetterCount_forward (a : J) :
    originalReverseTimeLetterCount (PCDual.GZ.original (I:=I) a) = 0 := rfl

theorem originalReverseTimeLetterCount_reverse (a : J) :
    originalReverseTimeLetterCount (PCDual.GZ.reverse (I:=I) a) = 1 := rfl

theorem originalReverseTimeLetterCount_time (i : I) :
    originalReverseTimeLetterCount (PCDual.GZ.time (J:=J) i) = 1 := rfl

def originalReverseTimeWordCount : List (Letter I J) → ℕ
  | [] => 0
  | a :: w => originalReverseTimeLetterCount a + originalReverseTimeWordCount w

theorem originalReverseTimeWordCount_append (l r : List (Letter I J)) :
    originalReverseTimeWordCount (l ++ r) =
      originalReverseTimeWordCount l + originalReverseTimeWordCount r := by
  induction l with
  | nil => simp [originalReverseTimeWordCount]
  | cons a l ih =>
    simp only [List.cons_append, originalReverseTimeWordCount, ih, Nat.add_assoc]

theorem originalReverseTimeWordCount_forwardWord (w : List J) :
    originalReverseTimeWordCount (w.map (PCDual.GZ.original (I:=I))) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, originalReverseTimeWordCount, originalReverseTimeLetterCount_forward,
      ih, zero_add]

def originalReverseTimeWordSign (w : List (Letter I J)) : k :=
  (-1 : k) ^ originalReverseTimeWordCount w

theorem originalReverseTimeWordSign_append (l r : List (Letter I J)) :
    originalReverseTimeWordSign (k:=k) (l ++ r) =
      originalReverseTimeWordSign (k:=k) l * originalReverseTimeWordSign (k:=k) r := by
  simp only [originalReverseTimeWordSign, originalReverseTimeWordCount_append, pow_add]

theorem originalReverseTimeWordSign_square (w : List (Letter I J)) :
    originalReverseTimeWordSign (k:=k) w * originalReverseTimeWordSign (k:=k) w = 1 := by
  change (-1 : k) ^ originalReverseTimeWordCount w * (-1 : k) ^ originalReverseTimeWordCount w = 1
  simp [← mul_pow]

variable (q : CompletedQuotient.GradedQuiver I J)

def originalReverseTimeParity : Module.End k ((PCDual.GZ.gamma q).Path → k) where
  toFun x p := originalReverseTimeWordSign (k:=k) p.arrows * x p
  map_add' x y := by
    funext p
    let s : k := originalReverseTimeWordSign (k:=k) p.arrows
    change s * (x p + y p) = s * x p + s * y p
    exact mul_add _ _ _
  map_smul' c x := by
    funext p
    let s : k := originalReverseTimeWordSign (k:=k) p.arrows
    change s * (c * x p) = c * (s * x p)
    exact mul_left_comm _ _ _

theorem originalReverseTimeParity_apply (x : (PCDual.GZ.gamma q).Path → k) (p : (PCDual.GZ.gamma q).Path) :
    originalReverseTimeParity q x p = originalReverseTimeWordSign (k:=k) p.arrows * x p := rfl

theorem originalReverseTimeParity_involutive :
    Function.Involutive (originalReverseTimeParity (k:=k) q) := by
  intro x
  funext p
  simp only [originalReverseTimeParity_apply, ← mul_assoc, originalReverseTimeWordSign_square, one_mul]

theorem originalReverseTimeParity_forwardWord (x : (PCDual.GZ.gamma q).Path → k) (p : (PCDual.GZ.gamma q).Path) (w : List J)
    (h : p.arrows = w.map (PCDual.GZ.original (I:=I))) :
    originalReverseTimeParity q x p = x p := by
  simp only [originalReverseTimeParity_apply, originalReverseTimeWordSign, h,
    originalReverseTimeWordCount_forwardWord, pow_zero, one_mul]

private theorem originalReverseTimeParity_full (x : (PCDual.GZ.gamma q).Path → k) (i : I)
    (w : List (Letter I J)) :
    full (PCDual.GZ.gamma q) (originalReverseTimeParity q x) i w =
      originalReverseTimeWordSign (k:=k) w * full (PCDual.GZ.gamma q) x i w := by
  by_cases h : (PCDual.GZ.gamma q).Composable i w
  · simp only [full, dif_pos h, originalReverseTimeParity_apply]
  · simp only [full, dif_neg h, mul_zero]

theorem originalReverseTimeParity_prod (x y : (PCDual.GZ.gamma q).Path → k) :
    originalReverseTimeParity q (prod x y) =
      prod (originalReverseTimeParity q x) (originalReverseTimeParity q y) := by
  funext p
  rw [originalReverseTimeParity_apply]
  unfold prod CompletedPathProduct.mul
  rw [← sumCuts_mul_left]
  apply sumCuts_congr
  intro l r h
  have hs : originalReverseTimeWordSign (k:=k) p.arrows =
      originalReverseTimeWordSign (k:=k) l * originalReverseTimeWordSign (k:=k) r := by
    rw [← h, originalReverseTimeWordSign_append]
  rw [hs, originalReverseTimeParity_full q x p.start l,
    originalReverseTimeParity_full q y (finish (PCDual.GZ.gamma q) p.start l) r]
  ac_rfl

#print axioms originalReverseTimeLetterCount_forward
#print axioms originalReverseTimeLetterCount_reverse
#print axioms originalReverseTimeLetterCount_time
#print axioms originalReverseTimeParity_involutive
#print axioms originalReverseTimeParity_forwardWord
#print axioms originalReverseTimeParity_prod
end HigherReconstruction.PCDual.GZ.Literal
end
