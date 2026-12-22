import HigherReconstruction.GMExt

/-!
# The cokernel is the cohomology of Hom of an actual free resolution
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]



variable {P Q L : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup L] [Module R L]

/- Three adjacent slices, with differentials Q → P → F coming
from the actual injections and surjections, not independent maps. -/
variable (e : Slice R N F M) (f : Slice R G P N) (g : Slice R L Q G)

theorem exact_at : Function.Exact (f.i.comp g.p) (e.i.comp f.p) := by
  intro x
  change e.i (f.p x) = 0 ↔ ∃ y, f.i (g.p y) = x
  rw [map_eq_zero_iff e.i e.inj,f.exactness]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨y,rfl⟩ := g.onto u
    exact ⟨y,hu⟩
  · rintro ⟨y,rfl⟩;exact ⟨_,rfl⟩

/-- Literal cycles of the dual cochain differential on the chosen term. -/
abbrev Cyc := {u : Module.Dual R P // ∀ t, u (f.i (g.p t)) = 0}

def relation : Setoid (Cyc f g) where
  r u v := ∃ h : Module.Dual R F, ∀ x, u.val x - v.val x = h (e.i (f.p x))
  iseqv := {
    refl := fun u => ⟨0,fun _ => sub_self _⟩
    symm := by
      rintro u v ⟨h,hh⟩
      refine ⟨-h,fun x => ?_⟩
      change _ = -h _
      rw [←hh,neg_sub]
    trans := by
      rintro u v w ⟨h,hh⟩ ⟨k,hk⟩
      refine ⟨h+k,fun x => ?_⟩
      change _ = h _ + k _
      rw [←hh,←hk,sub_add_sub_cancel] }

abbrev cohom := Quotient (relation e f g)

def rep (u : Module.Dual R N) : Cyc f g :=
  ⟨u.comp f.p, fun t => by rw [LinearMap.comp_apply,f.zero,map_zero]⟩

theorem related (u v : Module.Dual R N) :
    (LinearMap.range e.i.dualMap).quotientRel u v ↔
      (relation e f g).r (rep f g u) (rep f g v) := by
  rw [Submodule.quotientRel_def]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h,fun x => (LinearMap.congr_fun hh (f.p x)).symm⟩
  · rintro ⟨h,hh⟩
    refine ⟨h,LinearMap.ext fun y => ?_⟩
    obtain ⟨x,rfl⟩ := f.onto y
    exact (hh x).symm

theorem rep_onto : Function.Surjective (rep f g) := by
  intro t
  have hc : ∀ x, t.val (f.i x) = 0 := by
    intro x
    obtain ⟨y,rfl⟩ := g.onto x
    exact t.property y
  obtain ⟨u,hu⟩ := f.descend t.val hc
  exact ⟨u,Subtype.ext (LinearMap.ext hu)⟩

def compute : obstruction e ≃ cohom e f g :=
  Equiv.ofBijective (Quotient.map (rep f g) (fun a b => (related e f g a b).mp)) (by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      exact Quotient.sound ((related e f g a b).mpr (Quotient.exact h))
    · intro y
      refine Quotient.inductionOn y ?_
      intro t
      obtain ⟨u,rfl⟩ := rep_onto f g t
      exact ⟨Quotient.mk _ u,rfl⟩)

#print axioms exact_at
#print axioms compute

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace

