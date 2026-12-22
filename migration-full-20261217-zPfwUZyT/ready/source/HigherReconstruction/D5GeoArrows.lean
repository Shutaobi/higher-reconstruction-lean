import HigherReconstruction.D5GeoPaths
import Mathlib.Tactic.FinCases

/-! 
# Multiplication by primitive paths

These coefficient formulas apply to arbitrary infinite path series,
not just the dense finite polynomial subalgebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]

def e (i : V) : Paths R :=
  ⟨fun v s => if v = i ∧ s = [] then 1 else 0,by
    intro v s h
    dsimp only
    split
    · next he => exact (h (by rw [he.2]; trivial)).elim
    · rfl⟩

def arrow (a : Edge) : Paths R :=
  ⟨fun v s => if v = src a ∧ s = [a] then 1 else 0,by
    intro v s h
    dsimp only
    split
    · next he => exact (h (by rw [he.1,he.2]; exact ⟨rfl,trivial⟩)).elim
    · rfl⟩

theorem coeff_e (v i : V) (s : List Edge) :
    coeff (R:=R) v s (e i) = if v = i ∧ s = [] then 1 else 0 := rfl

theorem coeff_arrow (v : V) (a : Edge) (s : List Edge) :
    coeff (R:=R) v s (arrow a) = if v = src a ∧ s = [a] then 1 else 0 := rfl

theorem left (x : Paths R) (v i : V) (s : List Edge) :
    coeff (R:=R) v s (e i*x) = if v = i then coeff (R:=R) v s x else 0 := by
  rw [coeff_mul, sumCuts_only_first]
  · simp [finish,coeff_e,ite_mul]
  · intro l _ hl; simp [coeff_e,hl]

theorem right (x : Paths R) (v i : V) (s : List Edge) :
    coeff (R:=R) v s (x*e i) = if finish D v s = i then coeff (R:=R) v s x else 0 := by
  rw [coeff_mul, sumCuts_only_last]
  · simp [coeff_e,mul_ite]
  · intro _ r hr; simp [coeff_e,hr]

theorem orthogonal (i j : V) : (e i : Paths R) * e j = if i = j then e i else 0 := by
  apply ext
  intro v s
  rw [left]
  by_cases h : v = i
  · subst v; by_cases hij : i = j <;> simp [hij,coeff_e]
  · by_cases hij : i = j
    · subst j; simp [h,coeff_e]
    · simp [h,hij]

theorem one : (e 0 : Paths R) + e 1 + e 2 + e 3 + e 4 = 1 := by
  apply ext
  intro v s
  cases s with
  | nil => fin_cases v <;> simp [coeff_e,coeff_one]
  | cons => simp [coeff_e,coeff_one]

theorem left_arrow (a : Edge) (i : V) :
    e i * (arrow a : Paths R) = if i = src a then arrow a else 0 := by
  apply ext
  intro v s
  rw [left]
  by_cases h : i = src a
  · subst i; by_cases hv : v = src a <;> simp [hv, coeff_arrow]
  · by_cases hv : v = i
    · subst v; simp [h,coeff_arrow]
    · simp [hv,h]

theorem right_arrow (a : Edge) (i : V) :
    (arrow a : Paths R) * e i = if i = src (rev a) then arrow a else 0 := by
  apply ext
  intro v s
  rw [right]
  by_cases hs : s = [a]
  · subst s
    change (if src (rev a) = i then _ else _) = _
    by_cases h : i = src (rev a)
    · subst i; simp
    · simp [h,Ne.symm h]
  · by_cases h : i = src (rev a) <;> simp [h,hs,coeff_arrow]


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
