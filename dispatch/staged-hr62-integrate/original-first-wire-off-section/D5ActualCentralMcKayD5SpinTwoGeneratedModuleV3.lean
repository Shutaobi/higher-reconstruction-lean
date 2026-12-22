import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Basic

/-! A faithful commutative algebra reader identifies a two-generator
module upstairs with its actual ideal downstairs, when multiplication
by one common factor removes the spin character. This compares
R-modules, not just extensions of ideals to the upstairs ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u

section CommonRange
variable {R M N P : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
variable (f : M →ₗ[R] P) (g : N →ₗ[R] P)
  (hf : Function.Injective f) (hg : Function.Injective g)
  (hr : LinearMap.range f = LinearMap.range g)

def equivOfCommonLinearRange : M ≃ₗ[R] N :=
  (LinearEquiv.ofInjective f hf).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective g hg).symm)

theorem equivOfCommonLinearRange_reads (x : M) :
    g (equivOfCommonLinearRange f g hf hg hr x) = f x := by
  let e := LinearEquiv.ofInjective g hg
  let y := (LinearEquiv.ofEq _ _ hr) (LinearEquiv.ofInjective f hf x)
  have hy := e.apply_symm_apply y
  exact congrArg (fun v : LinearMap.range g => (v : P)) hy
end CommonRange

section TwoGenerated
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

def spinScalarProduct (d : S) : S →ₗ[R] S where
  toFun x := d * x
  map_add' x y := mul_add d x y
  map_smul' r x := by
    change d * (r • x) = r • (d * x)
    simpa only [Algebra.smul_def] using mul_left_comm d (algebraMap R S r) x

private theorem range_comp_submodule {M : Type u} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] S) (A : Submodule R M) :
    LinearMap.range (f.comp A.subtype) = A.map f := by
  ext z
  change (∃ x : A, f (x : M) = z) ↔ ∃ x : M, x ∈ A ∧ f x = z
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.property, hx⟩
  · rintro ⟨x, hx, hx'⟩
    exact ⟨⟨x, hx⟩, hx'⟩

private abbrev exactGenPair (R : Type u) [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (x y : M) : Submodule R M :=
  Submodule.span R ({x, y} : Set M)

variable (d x y : S) (z w : R)
local notation "C" => exactGenPair R x y
local notation "I" => exactGenPair R z w

theorem spinScalarProduct_common_range
    (hz : algebraMap R S z = d * x) (hw : algebraMap R S w = d * y) :
    LinearMap.range ((spinScalarProduct (R := R) d).comp (Submodule.subtype C)) =
      LinearMap.range ((Algebra.linearMap R S).comp (Submodule.subtype I)) := by
  simp only [range_comp_submodule, exactGenPair, Submodule.map_span]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton]
  change ({d * x, d * y} : Set S) = {algebraMap R S z, algebraMap R S w}
  rw [hz, hw]

def spinTwoGeneratedLinearEquiv
    (inject : Function.Injective (algebraMap R S))
    (cancel : Function.Injective (fun v : S => d * v))
    (hz : algebraMap R S z = d * x) (hw : algebraMap R S w = d * y) :
    C ≃ₗ[R] I :=
  equivOfCommonLinearRange ((spinScalarProduct (R := R) d).comp (Submodule.subtype C))
    ((Algebra.linearMap R S).comp (Submodule.subtype I))
    (cancel.comp Subtype.val_injective) (inject.comp Subtype.val_injective)
    (spinScalarProduct_common_range d x y z w hz hw)

theorem spinTwoGeneratedLinearEquiv_reads
    (inject : Function.Injective (algebraMap R S))
    (cancel : Function.Injective (fun v : S => d * v))
    (hz : algebraMap R S z = d * x) (hw : algebraMap R S w = d * y) (v : C) :
    algebraMap R S ((spinTwoGeneratedLinearEquiv d x y z w inject cancel hz hw v : I) : R) =
      d * (v : S) :=
  equivOfCommonLinearRange_reads _ _ _ _ (spinScalarProduct_common_range d x y z w hz hw) v

end TwoGenerated

#print axioms spinTwoGeneratedLinearEquiv
#print axioms spinTwoGeneratedLinearEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
end
