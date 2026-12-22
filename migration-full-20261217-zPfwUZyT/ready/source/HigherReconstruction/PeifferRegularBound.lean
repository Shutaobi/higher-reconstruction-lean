import HigherReconstruction.PeifferRegularLift

/-! # Adjoining one regular Jacobson variable raises right global dimension by at most one -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {R B M N : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

namespace Variable
variable (d : Variable R B) (k : Type u) [Field k] [Algebra k R]
  [IsNoetherianRing B]
open ExtTest

theorem regular_resolution (n : ℕ)
    [Module R N] [IsScalarTower R B N] [Module.Finite B N]
    (reg : d.Reg N) (t : Test k R n (d.Red N)) : Resolution B B N n := by
  induction n generalizing N with
  | zero =>
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' B N
    haveI := d.free_proj m
    haveI := d.projective k p hp reg (low k t)
    exact Resolution.base N
  | succ n ih =>
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' B N
    haveI := d.free_proj m
    let L := LinearMap.ker p
    haveI : Module.Finite B L :=
      Module.Finite.of_injective L.subtype L.subtype_injective
    have step : Test k R n (d.Red L) :=
      (shift k n (d.res L.subtype) (d.res p) (d.map_mono p reg)
        (d.map_onto p hp) (d.map_exact p hp)).mp t
    exact Resolution.step L.subtype p L.subtype_injective hp
      (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩)
      (ih (d.sub_reg p (d.free_reg m)) step)

include d in
theorem finite_step (n : ℕ)
    (h : ∀ (V : Type u) [AddCommGroup V] [Module R V], Test k R n V)
    [Module.Finite B N] : Resolution B B N (n+1) := by
  obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' B N
  let L := LinearMap.ker p
  haveI : Module.Finite B L :=
    Module.Finite.of_injective L.subtype L.subtype_injective
  exact Resolution.step L.subtype p L.subtype_injective hp
    (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩)
    (d.regular_resolution k n (d.sub_reg p (d.free_reg m)) (h (d.Red L)))

include d in
theorem all_step [Algebra k B] (n : ℕ)
    (h : ∀ (V : Type u) [AddCommGroup V] [Module R V], Test k R n V)
    (W : Type u) [AddCommGroup W] [Module B W] : Test k B (n+1) W := by
  apply cyclic k
  intro I
  exact resolution_test k B (d.finite_step (N:=B ⧸ I) k n h) le_rfl

#print axioms regular_resolution
#print axioms all_step
end Variable
end HigherReconstruction.FiniteQuotient

