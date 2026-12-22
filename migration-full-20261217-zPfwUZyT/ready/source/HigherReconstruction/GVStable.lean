import HigherReconstruction.FASequence
import HigherReconstruction.PeifferThrough

/-!
# Stable isomorphisms as pairs of maps inverse modulo finite-free factorizations
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1500000



structure StablePair (R M N : Type u) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] where
  a : M →ₗ[R] N
  b : N →ₗ[R] M
  ba : ViaFree (b.comp a - LinearMap.id)
  ab : ViaFree (a.comp b - LinearMap.id)

namespace StablePair

def symm (x : StablePair R M N) : StablePair R N M := ⟨x.b,x.a,x.ab,x.ba⟩

def ofEquiv (e : M ≃ₗ[R] N) : StablePair R M N where
  a := e.toLinearMap
  b := e.symm.toLinearMap
  ba := by
    rw [show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext e.symm_apply_apply,sub_self]
    exact (through_iff _).mp Through.zero
  ab := by
    rw [show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext e.apply_symm_apply,sub_self]
    exact (through_iff _).mp Through.zero

theorem correction (a : M →ₗ[R] N) (b : N →ₗ[R] M)
    (z : Module.End R N) (hz : ViaFree z) :
    ViaFree (b.comp (z.comp a)) := by
  obtain ⟨F,g,m,hf,fin,f,w,hw⟩ := hz
  exact ⟨F,g,m,hf,fin,f.comp a,b.comp w,fun x => congrArg b (hw (a x))⟩

theorem through_comp (x : StablePair R M N) (y : StablePair R N L) :
    ViaFree ((x.b.comp y.b).comp (y.a.comp x.a) - LinearMap.id) := by
  have h : (x.b.comp y.b).comp (y.a.comp x.a) - LinearMap.id =
      x.b.comp ((y.b.comp y.a - LinearMap.id).comp x.a) +
        (x.b.comp x.a - LinearMap.id) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply,map_sub]
    abel
  rw [h]
  exact (through_iff _).mp (Through.add ((through_iff _).mpr (correction _ _ _ y.ba))
    ((through_iff _).mpr x.ba))

def trans (x : StablePair R M N) (y : StablePair R N L) : StablePair R M L where
  a := y.a.comp x.a
  b := x.b.comp y.b
  ba := through_comp x y
  ab := through_comp y.symm x.symm

#print axioms ofEquiv
#print axioms trans
end StablePair

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

