import HigherReconstruction.FCLower
import HigherReconstruction.FDQuotient

/-!
# Repeatedly lower the projective-dimension bound along a module-regular sequence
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

/-- Every multiplication is injective after the preceding cuts and the last quotient is nonzero. -/
def Regular (M : Type u) [AddCommGroup M] [Module S M] (l : List S) : Prop :=
  Weak M l ∧ ∃ y : M, y ∉ part l M

theorem tail {x : S} {l : List S} (h : Regular M (x::l)) : Regular M l := by
  obtain ⟨a,y,hy⟩ := h
  rw [Weak] at a
  exact ⟨a.1,y,fun h => hy ((cons x l _).mpr ⟨y,h,0,by rw [smul_zero,add_zero]⟩)⟩

theorem ne {x : S} {l : List S} (h : Regular M (x::l)) : x ≠ 0 := by
  obtain ⟨_,y,hy⟩ := tail h
  have a := h.1
  rw [Weak] at a
  rintro rfl
  exact hy (a.2 y (by rw [zero_smul]; exact Submodule.zero_mem _))

theorem bound_congr (e : M ≃ₗ[S] N) (d : ℕ) (h : Bound S d N) : Bound S d M := by
  cases d with
  | zero =>
    rw [Bound] at h ⊢
    exact Module.Free.of_equiv e.symm
  | succ d =>
    rw [Bound] at h ⊢
    intro X F _ _ _ _ _ _ _ a
    exact h X F ⟨a.i,e.toLinearMap.comp a.p,a.inj,e.surjective.comp a.onto,
      fun x => (map_eq_zero_iff e e.injective).trans (a.exactness x)⟩

variable [IsLocalRing S] [IsDomain S] [IsNoetherianRing S] [Module.Finite S M]

theorem drop (l : List S) (hm : ∀ x ∈ l, x ∈ maximalIdeal S) (r : Regular M l)
    {d : ℕ} (a : Bound S (d + l.length) (level l M)) :
    Bound S d M := by
  induction l with
  | nil => exact bound_congr (openNil S M) d a
  | cons x l ih =>
    rw [show d + (x::l).length = d + l.length + 1 by simp [Nat.add_assoc]] at a
    exact ih (fun y hy => hm _ (List.mem_cons_of_mem _ hy)) (tail r)
      ((cut x l r.1).lower (hm x (List.mem_cons_self ..)) (ne r) a)

#print axioms bound_congr
#print axioms drop
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

