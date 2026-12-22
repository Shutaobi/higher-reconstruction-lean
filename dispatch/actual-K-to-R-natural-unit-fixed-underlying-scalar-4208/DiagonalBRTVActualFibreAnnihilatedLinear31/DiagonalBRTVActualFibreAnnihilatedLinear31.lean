import HigherReconstruction.DiagonalBRTVActualFibreAnnihilatedModule31
import Mathlib.RingTheory.Finiteness.Basic

/-! Linear maps with the original lower coefficient action induce the
same maps on the actual π-annihilated R modules. The finite generators
are unchanged and the original π-scalar readback is literal. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {M N : Type u} [AddCommGroup M] [Module (P k I) M] [AddCommGroup N]
variable (hM : ∀ x : M, F • x = 0)

def nativeFibreAnnihilatedOut31 [Module R N]
    (f : letI : Module (P k I) N := Module.compHom N s.π.toRingHom
      M →ₗ[P k I] N) :
    letI := nativeFibreAnnihilatedModule31 s hM
    M →ₗ[R] N := by
  letI := nativeFibreAnnihilatedModule31 s hM
  letI : Module (P k I) N := Module.compHom N s.π.toRingHom
  refine ⟨f.toAddMonoidHom,?_⟩
  intro r x
  obtain ⟨p,rfl⟩ := s.onto r
  change f (s.π p • x) = (s.π p) • f x
  exact (congrArg f (nativeFibreAnnihilatedModule_pi_smul31 s hM p x)).trans (f.map_smul p x)

def nativeFibreAnnihilatedLinearMap31 [Module (P k I) N] (hN : ∀ x : N, F • x = 0)
    (f : M →ₗ[P k I] N) :
    letI := nativeFibreAnnihilatedModule31 s hM
    letI := nativeFibreAnnihilatedModule31 s hN
    M →ₗ[R] N := by
  letI := nativeFibreAnnihilatedModule31 s hM
  letI := nativeFibreAnnihilatedModule31 s hN
  refine ⟨f.toAddMonoidHom,?_⟩
  intro r x
  change f (nativeFibreScalarLift31 s r • x) = nativeFibreScalarLift31 s r • f x
  exact f.map_smul _ _

def nativeFibreAnnihilatedIn31 [Module (P k I) N] (hN : ∀ x : N, F • x = 0)
    (f : M →ₗ[P k I] N) :
    letI := nativeFibreAnnihilatedModule31 s hN
    letI : Module (P k I) N := Module.compHom N s.π.toRingHom
    M →ₗ[P k I] N := by
  letI := nativeFibreAnnihilatedModule31 s hN
  let g := f.toAddMonoidHom
  have hm (p : P k I) (x : M) : g (p • x) = p • g x := f.map_smul p x
  have hp (p : P k I) (y : N) : s.π p • y = p • y :=
    nativeFibreAnnihilatedModule_pi_smul31 s hN p y
  letI : Module (P k I) N := Module.compHom N s.π.toRingHom
  refine ⟨g,?_⟩
  intro p x
  change g (p • x) = s.π p • g x
  exact (hm p x).trans (hp p (g x)).symm

theorem nativeFibreAnnihilatedFinite31 [Module.Finite (P k I) M] :
    letI := nativeFibreAnnihilatedModule31 s hM
    Module.Finite R M := by
  letI := nativeFibreAnnihilatedModule31 s hM
  letI : RingHomSurjective s.π.toRingHom := ⟨s.onto⟩
  let g : M →ₛₗ[s.π.toRingHom] M :=
    ⟨AddMonoidHom.id M,fun p x => (nativeFibreAnnihilatedModule_pi_smul31 s hM p x).symm⟩
  exact Module.Finite.of_surjective g (fun x => ⟨x,rfl⟩)

#print axioms nativeFibreAnnihilatedOut31
#print axioms nativeFibreAnnihilatedLinearMap31
#print axioms nativeFibreAnnihilatedIn31
#print axioms nativeFibreAnnihilatedFinite31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
