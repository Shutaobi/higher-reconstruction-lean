import HigherReconstruction.GVCompare

/-!
# Track an endomorphism through two arbitrary finite free covers
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1400000



/-- A chosen syzygy action need only be induced by a chain map on one
presentation. No strict agreement between different lifts is needed. -/
def Induces (s : Slice R N P M) (f : Module.End R M) (g : Module.End R N) : Prop :=
  ∃ v : Module.End R P, (∀ y, s.p (v y) = f (s.p y)) ∧ ∀ z, s.i (g z) = v (s.i z)

/-- On changing covers, we retain the actual lift of the identity too. -/
def Compares (s : Slice R N P M) (t : Slice R L Q M) (d : StablePair R N L) : Prop :=
  ∃ u : P →ₗ[R] Q, (∀ y, t.p (u y) = s.p y) ∧ ∀ x, t.i (d.a x) = u (s.i x)

variable (s : Slice R N P M) (t : Slice R L Q M)
variable {f : Module.End R M} {g : Module.End R N} {g' : Module.End R L}

theorem compare [Module.Free R P] [Module.Finite R P]
    [Module.Free R Q] [Module.Finite R Q] : ∃ d, Compares s t d := by
  obtain ⟨u,a,hu,ha⟩ := lift s t
  obtain ⟨v,b,hv,hb⟩ := lift t s
  exact ⟨⟨a,b,composite s t u a v b hu ha hv hb,composite t s v b u a hv hb hu ha⟩,u,hu,ha⟩

theorem change_of_cover {d : StablePair R N L}
    (h : Compares s t d) (p : Induces s f g) (q : Induces t f g') :
    ∃ w : P →ₗ[R] L, ∀ x, w (s.i x) = g' (d.a x) - d.a (g x) := by
  obtain ⟨u,hu,ha⟩ := h
  obtain ⟨v,hv,hb⟩ := p
  obtain ⟨r,hr,hc⟩ := q
  obtain ⟨w,hw⟩ := t.factor (r.comp u - u.comp v) (fun y => by
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub,hr,hu,hu,hv,sub_self])
  refine ⟨w,fun x => t.inj ?_⟩
  rw [hw,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub,hc,ha,ha,hb]

#print axioms compare
#print axioms change_of_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.StablePair

