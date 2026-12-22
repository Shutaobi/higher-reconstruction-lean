import HigherReconstruction.FCBase

/-!
# Removing a regular element lowers the universal free-syzygy bound by one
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


namespace Slice
variable (e : Slice S N F M)

include e in
theorem scalar_inj [IsDomain S] [Module.Free S F] [Module.Finite S F]
    {x : S} (hx : x ≠ 0) : Function.Injective (fun z : N => x • z) := by
  obtain ⟨n,f,g,_,hg,_⟩ := Module.Finite.exists_comp_eq_id_of_projective S F
  intro a b h
  apply e.inj
  apply hg
  have eq : x • g (e.i a) = x • g (e.i b) := by
    rw [←map_smul,←map_smul,←map_smul,←map_smul]
    exact congrArg (g ∘ e.i) h
  exact funext fun j => mul_left_cancel₀ hx (congrFun eq j)
end Slice

namespace Cut
variable [IsLocalRing S] [IsDomain S] [IsNoetherianRing S]
  {x : S} (t : Cut x M X) [Module.Finite S M]

theorem lower_aux (hx : x ∈ maximalIdeal S) (hn : x ≠ 0) (d : ℕ)
    (h : ∀ (N F : Type u) [AddCommGroup N] [Module S N] [Module.Finite S N]
      [AddCommGroup F] [Module S F] [Module.Finite S F] [Module.Free S F]
      (e : Slice S N F M), Bound S d (LinearMap.ker (t.p.comp e.p))) :
    Bound S d M := by
  induction d generalizing M X with
  | zero =>
    obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' S M
    let e := cover p hp
    have h₀ := h _ _ e
    rw [Bound] at h₀ ⊢
    letI := h₀
    exact e.free (t.bottom e hx)
  | succ d ih =>
    rw [Bound]
    intro N F _ _ _ _ _ _ _ e
    let u := standard x (e.scalar_inj hn)
    apply ih u
    intro Z G _ _ _ _ _ _ _ a
    obtain ⟨l⟩ := t.next_kernel (G:=G) e u a.p a.onto
    exact bound_step (h _ _ e) l

include t in
theorem lower (hx : x ∈ maximalIdeal S) (hn : x ≠ 0) {d : ℕ}
    (h : Bound S (d+1) X) : Bound S d M := by
  apply t.lower_aux hx hn d
  intro N F _ _ _ _ _ _ _ e
  exact bound_step h (t.coverOver e)

#print axioms Slice.scalar_inj
#print axioms lower_aux
#print axioms lower
end Cut
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

