import HigherReconstruction.PeifferCoinduction

/-! # Ext¹-vanishing as lifting or extension
All arguments use elementary diagrams of ordinary modules. The universal
coinduction embedding is used only after the comparison lemma. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A K P X M : Type u} [Ring A]
  [AddCommGroup K] [Module A K] [AddCommGroup P] [Module A P]
  [AddCommGroup X] [Module A X] [AddCommGroup M] [Module A M]

namespace Embedding

theorem descend (p : P →ₗ[A] X) (onto : Function.Surjective p)
    (f : P →ₗ[A] M) (ker : ∀ x, p x = 0 → f x = 0) :
    ∃ g : X →ₗ[A] M, ∀ x, g (p x) = f x := by
  have respect {x y} (e : p x = p y) : f x = f y :=
    sub_eq_zero.mp ((map_sub f x y).symm.trans (ker _ (by rw [map_sub,e,sub_self])))
  choose t ht using onto
  exact ⟨{
    toFun x := f (t x)
    map_add' x y := (respect (show p (t (x+y)) = p (t x+t y) by
      rw [map_add,ht,ht,ht])).trans (map_add f _ _)
    map_smul' c x := (respect (show p (t (c • x)) = p (c • t x) by
      rw [map_smul,ht,ht])).trans (map_smul f _ _) }, fun x => respect (ht _)⟩

variable (D : Embedding A M)

abbrev C := D.J ⧸ LinearMap.range D.ι
abbrev π : D.J →ₗ[A] D.C := (LinearMap.range D.ι).mkQ

theorem exact (x : D.J) : D.π x = 0 ↔ ∃ m, D.ι m = x :=
  Submodule.Quotient.mk_eq_zero _

theorem zero (x : M) : D.π (D.ι x) = 0 := (D.exact _).mpr ⟨x,rfl⟩

theorem factor (f : X →ₗ[A] D.J) (ker : ∀ x, D.π (f x) = 0) :
    ∃ g : X →ₗ[A] M, ∀ x, D.ι (g x) = f x := by
  choose t ht using fun x => (D.exact _).mp (ker x)
  exact ⟨{
    toFun := t
    map_add' x y := D.mono (by rw [map_add,ht,ht,ht,map_add])
    map_smul' a x := D.mono (by rw [map_smul,ht,ht,map_smul]; rfl) },ht⟩

def Lifts (X : Type u) [AddCommGroup X] [Module A X] : Prop :=
  ∀ f : X →ₗ[A] D.C, ∃ g : X →ₗ[A] D.J, ∀ x, D.π (g x) = f x

def Extends (i : K →ₗ[A] P) (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  ∀ f : K →ₗ[A] M, ∃ g : P →ₗ[A] M, ∀ x, g (i x) = f x

variable (i : K →ₗ[A] P) (p : P →ₗ[A] X) (inj : Function.Injective i)
  (onto : Function.Surjective p) (e : ∀ y, p y = 0 ↔ ∃ x, i x = y)

include onto inj e in
theorem iff_extends [Module.Projective A P] : D.Lifts X ↔ Extends i M := by
  constructor
  · intro h f
    obtain ⟨g,hg⟩ := Module.Injective.out i inj (D.ι.comp f)
    obtain ⟨w,hw⟩ := descend p onto (D.π.comp g) (by
      intro y hy
      obtain ⟨x,rfl⟩ := (e y).mp hy
      rw [LinearMap.comp_apply,hg,LinearMap.comp_apply,D.zero])
    obtain ⟨u,hu⟩ := h w
    obtain ⟨b,hb⟩ := D.factor (g-u.comp p) (by
      intro y
      rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hu,hw,LinearMap.comp_apply,sub_self])
    refine ⟨b,fun x => D.mono ?_⟩
    rw [hb,LinearMap.sub_apply,hg,LinearMap.comp_apply,LinearMap.comp_apply,
      (e _).mpr ⟨x,rfl⟩,map_zero,sub_zero]
  · intro h f
    obtain ⟨g,hg⟩ := Module.projective_lifting_property D.π (f.comp p)
      (Submodule.mkQ_surjective _)
    have eq (x) : D.π (g x) = f (p x) := LinearMap.congr_fun hg x
    obtain ⟨a,ha⟩ := D.factor (g.comp i) (by
      intro x
      rw [LinearMap.comp_apply,eq,(e _).mpr ⟨x,rfl⟩,map_zero])
    obtain ⟨b,hb⟩ := h a
    obtain ⟨w,hw⟩ := descend p onto (g-D.ι.comp b) (by
      intro y hy
      obtain ⟨x,rfl⟩ := (e y).mp hy
      rw [LinearMap.sub_apply,LinearMap.comp_apply,hb,ha,LinearMap.comp_apply,sub_self])
    refine ⟨w,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := onto y
    rw [hw,LinearMap.sub_apply,map_sub,LinearMap.comp_apply,eq,D.zero,sub_zero]

#print axioms iff_extends
end Embedding
end HigherReconstruction.FiniteQuotient

