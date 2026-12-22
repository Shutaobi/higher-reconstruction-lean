import HigherReconstruction.GGStalk

/-!
# From stalkwise isomorphisms to a principal open without finite presentation
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Zariski
open LocalizedModule
universe u
variable {R X Y : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (S : Submonoid R) (f : X →ₗ[R] Y)



def obstruction (x : X) (N : Submodule R X) : Ideal R where
  carrier := {a | a • x ∈ N}
  zero_mem' := by change (0:R) • x ∈ N;rw [zero_smul];exact N.zero_mem
  add_mem' := by
    intro a b ha hb
    change (a+b) • x ∈ N
    rw [add_smul];exact N.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change (a*b) • x ∈ N
    rw [mul_smul];exact N.smul_mem _ hb

theorem on_basic (a : R) (x : X) (N : Submodule R X)
    (h : ∀ (p : Ideal R) [p.IsPrime], a ∉ p → ∃ s : p.primeCompl, (s:R) • x ∈ N) :
    ∃ s : Submonoid.powers a, (s:R) • x ∈ N := by
  have rad : a ∈ (obstruction x N).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro p ⟨le,hp⟩
    letI := hp
    by_contra ha
    obtain ⟨s,hs⟩ := h p ha
    exact s.property (le hs)
  obtain ⟨m,hm⟩ := rad
  exact ⟨⟨a^m,m,rfl⟩,hm⟩

theorem principal (a : R)
    (h : ∀ (p : Ideal R) [p.IsPrime], a ∉ p → Function.Bijective (localized p.primeCompl f)) :
    Function.Bijective (RegularPair.localized a f) := by
  constructor
  · apply (test_inj _ _).mpr
    intro x hx
    have ex := on_basic a x (⊥ : Submodule R X) (by
      intro p hp ha
      obtain ⟨s,hs⟩ := (test_inj _ _).mp (h p ha).1 x hx
      exact ⟨s,hs⟩)
    obtain ⟨s,hs⟩ := ex
    exact ⟨s,hs⟩
  · apply (test_surj _ _).mpr
    intro y
    exact on_basic a y (LinearMap.range f) (fun p _ ha => (test_surj _ _).mp (h p ha).2 y)

#print axioms principal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Zariski

