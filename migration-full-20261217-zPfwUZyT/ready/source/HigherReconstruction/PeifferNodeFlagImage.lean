import HigherReconstruction.PeifferNodeTails

/-! # A proper epimorphic image of a three-dimensional domain cannot have a three-step flag -/
noncomputable section
namespace HigherReconstruction.PrimeGrowth
universe u
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

def Drops (A B : Type u) [CommRing A] [CommRing B] : Prop :=
  ∃ f : A →+* B, Function.Surjective f ∧ ∃ x : A, x ≠ 0 ∧ f x = 0

namespace Drops
variable (h : Drops A B)
include h

theorem transport (e : C ≃+* A) (g : B ≃+* D) : Drops C D := by
  obtain ⟨f,hf,x,n,hx⟩ := h
  exact ⟨g.toRingHom.comp (f.comp e.toRingHom), g.surjective.comp (hf.comp e.surjective),
    e.symm x,fun z => n (e.symm.injective (z.trans (map_zero e.symm).symm)),
    by change g (f (e (e.symm x))) = 0; rw [e.apply_symm_apply,hx,map_zero]⟩

theorem impossible [IsDomain A] (a : ThreeAbove A) (b : ThreeBelow B) : False := by
  obtain ⟨f,hf,x,n,hx⟩ := h
  obtain ⟨P,Q,R,S,hp,hq,hr,hs,u,v,w⟩ := b
  have strict : StrictMono (Ideal.comap f) := by
    intro p q h
    refine lt_of_le_not_ge (Ideal.comap_mono h.le) ?_
    intro le
    apply h.not_ge
    intro y hy
    obtain ⟨z,rfl⟩ := hf y
    exact le (show z ∈ Ideal.comap f q from hy)
  have first : (⊥ : Ideal A) < Ideal.comap f P := by
    refine lt_of_le_not_ge bot_le ?_
    intro z
    exact n (Ideal.mem_bot.mp (z (show x ∈ Ideal.comap f P from
      show f x ∈ P by rw [hx];exact P.zero_mem)))
  exact a _ _ _ _ _ Ideal.bot_prime (hp.comap f) (hq.comap f)
    (hr.comap f) (hs.comap f) first (strict u) (strict v) (strict w)

#print axioms transport
#print axioms impossible
end Drops
end HigherReconstruction.PrimeGrowth

