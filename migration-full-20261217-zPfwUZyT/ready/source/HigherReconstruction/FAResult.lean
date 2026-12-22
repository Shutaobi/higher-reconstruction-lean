import HigherReconstruction.FAPrime
import HigherReconstruction.FAClosed

/-!
# An actual two-periodic complete resolution forces freeness at every regular prime
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]


structure Total (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] where
  N : Type u
  [nadd : AddCommGroup N]
  [nmod : Module R N]
  [nf : Module.Finite R N]
  F : Type u
  [fadd : AddCommGroup F]
  [fmod : Module R F]
  [ff : Module.Free R F]
  G : Type u
  [gadd : AddCommGroup G]
  [gmod : Module R G]
  [gf : Module.Free R G]
  left : Slice R N F M
  right : Slice R M G N
  dual_left : left.Extends R
  dual_right : right.Extends R

attribute [instance] Total.nadd Total.nmod Total.nf Total.fadd Total.fmod Total.ff
  Total.gadd Total.gmod Total.gf
attribute [local instance] localized_finite

variable [IsDomain R] [IsNoetherianRing R] [Module.Finite R M] (d : Total R M)

include d in
theorem free_regular : FreeOnRegular R M := by
  intro P hp h
  obtain ⟨n,r⟩ := h
  letI := localPrime P (loc P)
  letI := noeth P.primeCompl
  letI := free_loc (F:=d.F) P.primeCompl
  letI := free_loc (F:=d.G) P.primeCompl
  let e := specialize P.primeCompl d.left
  let f := specialize P.primeCompl d.right
  have ext := (e.resolved f (dual_loc P d.left d.dual_left)
    (dual_loc P d.right d.dual_right) r).1
  apply e.free
  intro v
  let l := residueEquiv P
  obtain ⟨g,hg⟩ := ext (l.toLinearMap.comp v)
  refine ⟨l.symm.toLinearMap.comp g,fun y => ?_⟩
  rw [LinearMap.comp_apply,hg,LinearMap.comp_apply]
  exact l.symm_apply_apply _

#print axioms free_regular
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

