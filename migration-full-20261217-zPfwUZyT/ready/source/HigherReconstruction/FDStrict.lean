import HigherReconstruction.FDWeak

/-!
# The kernel of a cover remains embedded on reduction by a regular sequence
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable (e : Slice S N F M)

theorem strict (l : List S) (h : Weak M l) (n : N) (hn : e.i n ∈ part l F) :
    n ∈ part l N := by
  induction l generalizing n with
  | nil =>
    have hz := (nil _).mp hn
    exact (nil _).mpr (e.inj (hz.trans (map_zero e.i).symm))
  | cons x l ih =>
    rw [Weak] at h
    obtain ⟨y,hy,z,he⟩ := (cons _ _ _).mp hn
    have ep : e.p y + x • e.p z = 0 := by rw [←map_smul,←map_add,he,e.zero]
    have h₀ := maps l e.p hy
    have h₁ : x • e.p z ∈ part l M := by
      rw [eq_neg_of_add_eq_zero_right ep]
      exact Submodule.neg_mem _ h₀
    obtain ⟨u,hu,hu'⟩ := lifts l e.p e.onto (h.2 _ h₁)
    obtain ⟨w,hw⟩ := (e.exactness (z-u)).mp (by rw [map_sub,hu',sub_self])
    have ee : e.i (n-x • w) = y+x • u := by
      rw [map_sub,map_smul,hw,smul_sub,←he]
      rw [add_sub_assoc,sub_sub_cancel]
    have eq : n-x • w ∈ part l N :=
      ih h.1 _ (by rw [ee]; exact (part l F).add_mem hy ((part l F).smul_mem _ hu))
    exact (cons _ _ _).mpr ⟨_,eq,w,sub_add_cancel _ _⟩

include e in
theorem step (x : S) (l : List S) (h : Weak M l) (a : Weak F (x::l)) :
    Weak N (x::l) := by
  induction l generalizing x with
  | nil =>
    rw [Weak] at a ⊢
    refine ⟨trivial,fun n hn => strict e [] h _ (a.2 _ ?_)⟩
    rw [←map_smul]
    exact maps _ e.i hn
  | cons y l ih =>
    rw [Weak] at a ⊢
    have hy : Weak M l := by rw [Weak] at h; exact h.1
    refine ⟨ih y hy a.1,fun n hn => strict e _ h _ (a.2 _ ?_)⟩
    rw [←map_smul]
    exact maps _ e.i hn

#print axioms strict
#print axioms step
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

