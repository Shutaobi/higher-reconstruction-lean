import HigherReconstruction.FASequence

/-!
# Dimension shifting through finite projective resolutions of arbitrary targets
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]


namespace Slice
variable (e : Slice R N F M) (f : Slice R M G N)

theorem shift [Module.Projective R G] {P K : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
    (t : Slice R K P X)
    (hp : e.Extends P) (hk : f.Extends K) :
    e.Extends X := by
  intro v
  obtain ⟨b,hb⟩ := Module.projective_lifting_property t.p (v.comp f.p) t.onto
  have eq (x : G) : t.p (b x) = v (f.p x) := LinearMap.congr_fun hb x
  obtain ⟨a,ha⟩ := t.factor (b.comp f.i)
    (fun x => by rw [LinearMap.comp_apply,eq,f.zero,map_zero])
  obtain ⟨c,hc⟩ := hk a
  let d := b - t.i.comp c
  obtain ⟨u,hu⟩ := f.descend d (fun m => by
    change b (f.i m) - t.i (c (f.i m)) = 0
    rw [hc,ha,LinearMap.comp_apply,sub_self])
  obtain ⟨w,hw⟩ := hp u
  refine ⟨t.p.comp w,fun n => ?_⟩
  obtain ⟨x,rfl⟩ := f.onto n
  rw [LinearMap.comp_apply,hw,hu]
  change t.p (b x - t.i (c x)) = _
  rw [map_sub,eq,t.zero,sub_zero]

variable {T : Type u} [CommRing T] [Algebra T R]
    [Module T X] [IsScalarTower T R X] [Module.Finite T X]
    [Module.Projective R F] [Module.Projective R G]

theorem resolved (he : e.Extends R) (hf : f.Extends R)
    {n : ℕ} (r : Resolution T R X n) : e.Extends X ∧ f.Extends X := by
  induction r with
  | base X =>
    letI := Module.Finite.of_restrictScalars_finite T R X
    exact ⟨e.proj he,f.proj hf⟩
  | @step X P K _ _ _ _ _   _ _ _ _ _ _   _ _ _ _ _   i p inj onto exactness _ rest ih =>
    letI := Module.Finite.of_restrictScalars_finite T R P
    let t : Slice R K P X := ⟨i,p,inj,onto,exactness⟩
    exact ⟨e.shift f t (e.proj he) ih.2, f.shift e t (f.proj hf) ih.1⟩

#print axioms shift
#print axioms resolved
end Slice
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

