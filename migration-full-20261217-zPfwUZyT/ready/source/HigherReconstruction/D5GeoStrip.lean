import HigherReconstruction.D5GeoArrows

/-!
# Stripping the first or last arrow from an infinite path series

No finiteness, density or continuity hypothesis on test elements is used.
In particular we can test centrality in the end corner algebraically.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]
open Edge

theorem snoc (w : List Edge) (a : Edge) (f : List Edge → List Edge → R) :
    sumCuts f (w ++ [a]) = sumCuts (fun l r => f l (r ++ [a])) w + f (w ++ [a]) [] := by
  induction w generalizing f with
  | nil => rfl
  | cons h w ih =>
    rw [List.cons_append,sumCuts,ih,sumCuts,add_assoc,List.cons_append]

theorem prepend (x : Paths R) (v : V) (a h : Edge) (w : List Edge) :
    coeff (R:=R) v (h::w) (arrow a*x) =
      if v = src a ∧ h = a then coeff (R:=R) (src (rev a)) w x else 0 := by
  rw [coeff_mul,sumCuts,sumCuts_only_first]
  · by_cases c : h = a
    · subst h; simp [coeff_arrow,finish,D,ite_mul]
    · simp [coeff_arrow,c]
  · intro l _ hl; simp [coeff_arrow,hl]

theorem append (x : Paths R) (v : V) (a h : Edge) (w : List Edge) :
    coeff (R:=R) v (w++[h]) (x*arrow a) =
      if finish D v w = src a ∧ h = a then coeff (R:=R) v w x else 0 := by
  rw [coeff_mul,snoc,sumCuts_only_last]
  · simp [coeff_arrow,mul_ite]
  · intro _ r hr
    cases r with
    | nil => contradiction
    | cons => simp [coeff_arrow]

def lstrip (a : Edge) (x : Paths R) : Paths R :=
  ⟨fun v w => if v = src (rev a) then coeff (R:=R) (src a) (a::w) x else 0,by
    intro v w h
    dsimp only
    split
    · next he =>
      subst v
      exact coeff_zero x _ _ fun hw => h hw.2
    · rfl⟩

def rstrip (a : Edge) (x : Paths R) : Paths R :=
  ⟨fun v w => coeff (R:=R) v (w++[a]) x,by
    intro v w h
    exact coeff_zero x _ _ fun hw => h ((composable_append _ _ _ _).mp hw).1⟩

theorem left_nonempty (x : Paths R) (v : V) (a : Edge) (w : List Edge) :
    coeff (R:=R) v (a::w) (arrow a*lstrip a x) = coeff (R:=R) v (a::w) x := by
  rw [prepend]
  by_cases h : v = src a
  · subst v; rw [if_pos ⟨rfl,rfl⟩]
    change (if src (rev a) = src (rev a) then _ else _) = _
    rw [if_pos rfl]
  · rw [if_neg fun he => h he.1,coeff_zero x v (a::w) fun hw => h hw.1.symm]

theorem right_nonempty (x : Paths R) (v : V) (a : Edge) (w : List Edge) :
    coeff (R:=R) v (w++[a]) (rstrip a x*arrow a) = coeff (R:=R) v (w++[a]) x := by
  rw [append]
  by_cases h : finish D v w = src a
  · rw [if_pos ⟨h,rfl⟩];rfl
  · rw [if_neg fun he => h he.1,coeff_zero x v (w++[a]) fun hw =>
      h ((composable_append D v w [a]).mp hw).2.1.symm]


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
