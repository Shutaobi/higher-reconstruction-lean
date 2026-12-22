import HigherReconstruction.PeifferExtLift

/-! # Ordinary dimension shifting and the Baer test for cyclic modules -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A K P X M : Type u} [Ring A]
  [AddCommGroup K] [Module A K] [AddCommGroup P] [Module A P]
  [AddCommGroup X] [Module A X] [AddCommGroup M] [Module A M]

namespace Embedding

variable (D : Embedding A M) (i : K →ₗ[A] P) (p : P →ₗ[A] X) (inj : Function.Injective i)
  (onto : Function.Surjective p) (e : ∀ y, p y = 0 ↔ ∃ x, i x = y)

theorem projective_lifts [Module.Projective A X] : D.Lifts X := by
  intro f
  obtain ⟨g,hg⟩ := Module.projective_lifting_property D.π f (Submodule.mkQ_surjective _)
  exact ⟨g,fun x => LinearMap.congr_fun hg x⟩

include inj in
theorem iff_cover [Module.Projective A P] : D.Lifts K ↔ Extends i D.C := by
  constructor
  · intro h f
    obtain ⟨g,hg⟩ := h f
    obtain ⟨u,hu⟩ := Module.Injective.out i inj g
    exact ⟨D.π.comp u,fun x => by rw [LinearMap.comp_apply,hu,hg]⟩
  · intro h f
    obtain ⟨g,hg⟩ := h f
    obtain ⟨u,hu⟩ := Module.projective_lifting_property D.π g (Submodule.mkQ_surjective _)
    exact ⟨u.comp i,fun x => (LinearMap.congr_fun hu (i x)).trans (hg x)⟩

include inj onto e in
theorem shift [Module.Projective A P] (E : Embedding A D.C) :
    E.Lifts X ↔ D.Lifts K :=
  (E.iff_extends i p inj onto e).trans (D.iff_cover i inj).symm

theorem baer (h : ∀ I : Ideal A, D.Lifts (A ⧸ I)) : Module.Injective A M := by
  apply Module.Baer.injective
  intro I f
  have eq (y : A) : I.mkQ y = 0 ↔ ∃ x, I.subtype x = y := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
  obtain ⟨g,hg⟩ := (D.iff_extends I.subtype I.mkQ I.subtype_injective
    I.mkQ_surjective eq).mp (h I) f
  exact ⟨g,fun x hx => hg ⟨x,hx⟩⟩

theorem injective_lifts (j : Module.Injective A M) : D.Lifts X := by
  let p : (X →₀ A) →ₗ[A] X := Finsupp.linearCombination A id
  have onto : Function.Surjective p := fun x => ⟨Finsupp.single x 1,by simp [p]⟩
  let L := LinearMap.ker p
  have eq (y) : p y = 0 ↔ ∃ x, L.subtype x = y :=
    ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
  apply (D.iff_extends L.subtype p L.subtype_injective onto eq).mpr
  exact fun f => j.out _ L.subtype_injective f

theorem projective_of_split_kernel [Module.Projective A P]
    (p : P →ₗ[A] X) (ep : Function.Surjective p)
    (ext : Extends (LinearMap.ker p).subtype (LinearMap.ker p)) :
    Module.Projective A X := by
  let L := LinearMap.ker p
  obtain ⟨r,hr⟩ := ext LinearMap.id
  obtain ⟨s,hs⟩ := descend p ep (LinearMap.id - L.subtype.comp r) (by
    intro y hy
    let z : L := ⟨y,hy⟩
    change L.subtype z - L.subtype (r (L.subtype z)) = 0
    rw [hr,LinearMap.id_apply,sub_self])
  apply Module.Projective.of_split s p
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := ep x
  rw [LinearMap.comp_apply,hs,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,map_sub]
  exact sub_eq_self.mpr (r y).property

#print axioms shift
#print axioms baer
#print axioms injective_lifts
#print axioms projective_of_split_kernel
end Embedding
end HigherReconstruction.FiniteQuotient

