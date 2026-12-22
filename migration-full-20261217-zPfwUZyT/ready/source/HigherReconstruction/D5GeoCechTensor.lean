import HigherReconstruction.CompletedBarFlatComplex

/-!
# Descending through an augmented flat Čech complex

The base change B → O need not be flat. Restrict each differential
to the kernel of the next; the two exact rows give tensor-exactness
at the adjacent pair. The two elementary flat-kernel and purity
lemmas were proved for §6.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Cech
open scoped TensorProduct
open CompletedBarFlatComplex
variable {B : Type*} [CommRing B]


variable {X Y Z T : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup T]
  [Module B X] [Module B Y] [Module B Z] [Module B T]
  {f : X →ₗ[B] Y} {g : Y →ₗ[B] Z} {d : Z →ₗ[B] T}

def core (h : Function.Exact f g) : X →ₗ[B] LinearMap.ker g :=
  f.codRestrict _ (fun x => h.apply_apply_eq_zero x)

theorem core_onto (h : Function.Exact f g) : Function.Surjective (core h) := by
  intro z
  obtain ⟨x,hx⟩ := (h z.val).mp z.property
  exact ⟨x,Subtype.ext hx⟩

theorem core_factor (h : Function.Exact f g) :
    (LinearMap.ker g).subtype.comp (core h) = f := rfl

theorem core_exact (e : Function.Exact f g) (h : Function.Exact g d) :
    Function.Exact f (core h) := by
  intro y
  rw [← e]
  exact ⟨fun a => congrArg Subtype.val a, fun a => Subtype.ext a⟩

theorem core_short (h : Function.Exact f g) :
    Function.Exact (LinearMap.ker f).subtype (core h) :=
  core_exact (LinearMap.exact_subtype_ker_map f) h

theorem descend (h : Function.Exact f g) [Module.Flat B X] [Module.Flat B (LinearMap.ker g)] :
    Module.Flat B (LinearMap.ker f) :=
  flat_left_of_flat_mid_quotient (LinearMap.ker f).subtype (core h)
    (LinearMap.ker f).subtype_injective (core_short h) (core_onto h)

variable (W : Type*) [AddCommGroup W] [Module B W]

theorem tensor_left (e : Function.Exact f g) (h : Function.Exact g d)
    (hf : Function.Injective f) [Module.Flat B (LinearMap.ker d)] :
    Function.Injective (f.lTensor W) :=
  tensor_left_inj_of_flat_quotient f (core h) hf (core_exact e h) (core_onto h) W

theorem tensor_kernel (h : Function.Exact f g) [Module.Flat B (LinearMap.ker g)] :
    Function.Injective ((LinearMap.ker f).subtype.lTensor W) :=
  tensor_left_inj_of_flat_quotient _ (core h) (LinearMap.ker f).subtype_injective
    (core_short h) (core_onto h) W

theorem tensor_pair (e : Function.Exact f g) (h : Function.Exact g d)
    (hi : Function.Injective ((LinearMap.ker d).subtype.lTensor W)) :
    Function.Exact (f.lTensor W) (g.lTensor W) := by
  have he := lTensor_exact W (core_exact e h) (core_onto h)
  have eq : ((LinearMap.ker d).subtype.lTensor W).comp ((core h).lTensor W) = g.lTensor W := by
    rw [← LinearMap.lTensor_comp,core_factor]
  intro y
  rw [← he,← eq,LinearMap.comp_apply]
  exact ⟨fun h0 => hi (h0.trans (map_zero _).symm),fun h0 => by rw [h0,map_zero]⟩


end Cech

end HigherReconstruction.D5Contact.Formal.Geometry
