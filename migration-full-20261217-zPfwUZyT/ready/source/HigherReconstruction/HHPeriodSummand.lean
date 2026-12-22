import HigherReconstruction.HHPeriodOwnGenerator

/-!
# Removing the perfect summand and detecting the full case

The comparison needs just the image of the elementary split exact
sequence R → R⊕M → M. The NCCR application below uses exhaust only
after independently proving generation.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {C : Cat.{u} O} {X Y Z M : O}
  {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X}

theorem Triangle.drop_first (t : C.Triangle a b c) (z : C.IsZero X) :
    ∃ e : C.Iso Y Z 0, e.hom = b := by
  apply C.iso_of_post t.gb
  intro T
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y h
    obtain ⟨f,_,e⟩ := t.factor y.property (congrArg Subtype.val h)
    apply Subtype.ext
    exact e.symm.trans (by rw [C.to_zero z f,C.zero_mul];rfl)
  · intro w
    exact (t.cov₂ T 0 w).mp (Subtype.ext (C.to_zero z _))

theorem finite_prod (R B E : Type u) [CommRing R]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup E] [Module R E] [Module.Finite R E] : Module.Finite R (B × E) := by
  let i := LinearMap.inl R B E
  let j := LinearMap.inr R B E
  have t : (⊤ : Submodule R (B × E)) = Submodule.map i ⊤ ⊔ Submodule.map j ⊤ := by
    symm
    apply top_unique
    rintro ⟨b,e⟩ _
    exact Submodule.mem_sup.mpr ⟨i b,⟨b,Submodule.mem_top,rfl⟩,j e,
      ⟨e,Submodule.mem_top,rfl⟩,Prod.ext (add_zero b) (zero_add e)⟩
  constructor
  rw [t]
  exact (Module.Finite.fg_top.map i).sup (Module.Finite.fg_top.map j)

attribute [local instance] finite_prod

def drop_free {R : Type u} [CommRing R] (C : Cat.{u} O)
    (Γ : ∀ (U : Type u) [AddCommGroup U] [Module R U] [Module.Finite R U], O)
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (z : C.IsZero (Γ R))
    (seq : ∀ {B E D : Type u} [AddCommGroup B] [Module R B] [Module.Finite R B]
      [AddCommGroup E] [Module R E] [Module.Finite R E]
      [AddCommGroup D] [Module R D] [Module.Finite R D] (i : B →ₗ[R] E) (p : E →ₗ[R] D),
      Function.Injective i → Function.Surjective p → (∀ y, p y = 0 ↔ ∃ x, i x = y) →
      ∃ (a : C.Hom (Γ B) (Γ E)) (b : C.Hom (Γ E) (Γ D)) (c : C.Hom (Γ D) (Γ B)),
        C.Triangle a b c) : C.Iso (Γ (R × N)) (Γ N) 0 := by
  apply Classical.choice
  have i : Function.Injective (LinearMap.inl R R N) := fun _ _ h => congrArg Prod.fst h
  have p : Function.Surjective (LinearMap.snd R R N) := fun n => ⟨(0,n),rfl⟩
  have e : ∀ y, LinearMap.snd R R N y = 0 ↔ ∃ x, LinearMap.inl R R N x = y := by
    rintro ⟨r,n⟩
    change n = 0 ↔ ∃ x, (x,(0 : N)) = (r,n)
    constructor
    · rintro rfl
      exact ⟨r,rfl⟩
    · rintro ⟨x,h⟩
      exact (congrArg Prod.snd h).symm
  obtain ⟨_,_,_,t⟩ := seq _ _ i p e
  obtain ⟨u,_⟩ := t.drop_first z
  exact ⟨u⟩

namespace DG
variable {k : Type u} [Field k] [Enriched k C] (B : DG k C)

def inclusion (P : O → Prop) : Strict (B.full P) B (C.includeFull P) where
  actual := {
    raw := B.chain.raw.includeFull P
    linear _ _ := rfl
    chain _ := rfl }
  square X Y i a := by
    obtain ⟨w,rfl⟩ := (HHBarMap.DGSide.At.boundaries (B.chain.raw.space k X.val Y.val)
      (B.chain.d X.val Y.val) i).mkQ_surjective a
    rfl

theorem inclusion_quasi (h : C.Generator M) : (B.inclusion (C.thickOf M)).Quasi := by
  apply (B.inclusion (C.thickOf M)).quasi_iff.mpr
  refine ⟨C.include_ff _,?_⟩
  intro Y
  exact ⟨⟨Y,fun P t p => h P t p Y⟩,⟨Iso.refl C Y⟩⟩

def exhaust (h : C.Generator M) : Path (B.full (C.thickOf M)).world B.world :=
  Path.step (B.inclusion _) (B.inclusion_quasi h)

end DG
end Cat

end HigherReconstruction.Periodic
