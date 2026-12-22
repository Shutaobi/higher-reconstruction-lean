import HigherReconstruction.PeifferRegularNakayama

/-! # A projective special fibre lifts when the variable is regular
No freeness theorem for projectives over local rings is required:
one lifts a linear retraction of the *kernel* of a finite free cover. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {R B M N : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

namespace Variable
variable (d : Variable R B) (k : Type u) [Field k] [Algebra k R]
  [Module R M] [IsScalarTower R B M] [Module R N] [IsScalarTower R B N]
  [IsNoetherianRing B]

include k in
theorem projective (p : M →ₗ[B] N) (onto : Function.Surjective p)
    [Module.Finite B M] [Module.Projective B M] [Module.Projective R (d.Red M)]
    (reg : d.Reg N) (q : Module.Projective R (d.Red N)) : Module.Projective B N := by
  let L := LinearMap.ker p
  let D := enough k R (d.Red L)
  haveI : Module.Finite B L :=
    Module.Finite.of_injective L.subtype L.subtype_injective
  have e : Embedding.Extends (d.res L.subtype) (d.Red L) :=
    (D.iff_extends (d.res L.subtype) (d.res p) (d.map_mono p reg)
      (d.map_onto p onto) (d.map_exact p onto)).mp D.projective_lifts
  obtain ⟨r,hr⟩ := e LinearMap.id
  obtain ⟨g,hg⟩ := d.lift_split L.subtype r hr
  apply Embedding.projective_of_split_kernel p onto
  intro f
  exact ⟨f.comp g,fun x => congrArg f (hg x)⟩

end Variable
#print axioms Variable.projective
end HigherReconstruction.FiniteQuotient

