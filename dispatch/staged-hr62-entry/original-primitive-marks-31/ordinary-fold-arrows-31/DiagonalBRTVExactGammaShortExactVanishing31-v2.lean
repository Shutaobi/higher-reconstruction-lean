import HigherReconstruction.PeifferExactImage
import HigherReconstruction.HHPeriodSummand
import Mathlib.Algebra.Module.Projective

/-! Exact-image vanishing uses the actual triangle of the specified
short exact sequence. In particular an actual surjection whose actual
kernel image vanishes gives an inverse to the same raw Γ-map. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v
variable {O : Type v} {C : Cat.{u} O} {X Y Z : O}
variable {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X}

theorem Triangle.originalZeroThird31 (t : C.Triangle a b c)
    (hx : C.IsZero X) (hy : C.IsZero Y) : C.IsZero Z := by
  have h : C.mul (C.one Z) c = 0 := C.to_zero hx _
  obtain ⟨g,hg⟩ := (t.cov₂ Z 0 ⟨C.one Z,C.one_mem Z⟩).mp (Subtype.ext h)
  have e := congrArg Subtype.val hg
  change C.mul g.val b = C.one Z at e
  exact e.symm.trans (by rw [C.to_zero hy g.val,C.zero_mul])

theorem originalZeroThick31 (C : Cat.{u} O) : C.Thick C.IsZero := by
  constructor
  · intro X Y s i p _ _ e hY
    change C.one X = 0
    rw [← e,C.to_zero hY i,C.zero_mul]
  · intro X Y Z a b c t hX hY
    exact t.originalZeroThird31 hX hY

#print axioms Triangle.originalZeroThird31
#print axioms originalZeroThick31
end HigherReconstruction.Periodic.Cat

namespace HigherReconstruction.FiniteQuotient.ExactImage
open HigherReconstruction.Periodic
universe u v
variable {R : Type u} [CommRing R] {O : Type v} {C : Cat.{u} O}
variable {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], O}
variable (J : ExactImage R C Γ)

include J in
theorem originalGamma_subsingleton_zero31 (N : Type u) [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Subsingleton N] : C.IsZero (Γ N) := by
  have h : (LinearMap.id : N →ₗ[R] N) = 0 := LinearMap.ext (fun _ => Subsingleton.elim _ _)
  change C.one (Γ N) = 0
  rw [← J.identity N,h,map_zero]

include J in
theorem originalGamma_finiteProjective_zero31 (sh : C.Shifts) (co : C.Cones) (hR : C.IsZero (Γ R))
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] : C.IsZero (Γ N) := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R N
  obtain ⟨i,hi⟩ := Module.projective_lifting_property g (LinearMap.id : N →ₗ[R] N) hg
  exact J.retract C.originalZeroThick31 i g hi (J.powers C.originalZeroThick31 sh co hR n)

variable {A B D : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A]
  [AddCommGroup B] [Module R B] [Module.Finite R B]
  [AddCommGroup D] [Module R D] [Module.Finite R D]

include J in
theorem originalGamma_shortExact_zeroThird31 (i : A →ₗ[R] B) (q : B →ₗ[R] D)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : ∀ x, q x = 0 ↔ ∃ y, i y = x)
    (hA : C.IsZero (Γ A)) (hB : C.IsZero (Γ B)) : C.IsZero (Γ D) := by
  obtain ⟨_,t⟩ := J.seq i q hi hq hex
  exact t.originalZeroThird31 hA hB

theorem originalGamma_surjIso_of_kernel_zero31 (q : B →ₗ[R] D)
    [Module.Finite R (LinearMap.ker q)]
    (hq : Function.Surjective q) (hk : C.IsZero (Γ (LinearMap.ker q))) :
    ∃ e : C.Iso (Γ B) (Γ D) 0, e.hom = J.map q := by
  let i := (LinearMap.ker q).subtype
  have he (x : B) : q x = 0 ↔ ∃ y, i y = x :=
    ⟨fun h => ⟨⟨x,LinearMap.mem_ker.mpr h⟩,rfl⟩,
      fun ⟨y,e⟩ => (congrArg q e).symm.trans (LinearMap.mem_ker.mp y.property)⟩
  obtain ⟨_,t⟩ := J.seq i q Subtype.val_injective hq he
  exact t.drop_first hk

#print axioms originalGamma_subsingleton_zero31
#print axioms originalGamma_finiteProjective_zero31
#print axioms originalGamma_shortExact_zeroThird31
#print axioms originalGamma_surjIso_of_kernel_zero31
end HigherReconstruction.FiniteQuotient.ExactImage
end
