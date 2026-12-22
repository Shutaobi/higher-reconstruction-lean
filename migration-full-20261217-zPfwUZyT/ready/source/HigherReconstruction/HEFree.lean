import HigherReconstruction.HEImage
import HigherReconstruction.PeifferThrough

/-!
# A free factorization removes the lifting obstruction after multiplication
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



open Cech.Time
variable {t x : R} {q : N →ₗ[R] B}

/-- Explicit free factorization modulo t, not projectivity of M. -/
def NullPower (M : Type u) [AddCommGroup M] [Module R M] (t x : R) : Prop :=
  ∃ (n : ℕ) (a : Module.End R M),
    ViaFree (x^n • (1 : Module.End R M) - t • a)

theorem Principal.time (qt : Principal t q) (b : B) : t • b = 0 := by
  obtain ⟨a,rfl⟩ := qt.onto b
  rw [←map_smul]
  exact (qt.ker _).mpr ⟨a,rfl⟩

theorem via (qt : Principal t q) (β : M →ₗ[R] B) (a : Module.End R M)
    (f : ViaFree a) : β.comp a ∈ LinearMap.range (compare M qt) := by
  obtain ⟨F,add,mod,free,finite,i,p,cut⟩ := f
  obtain ⟨g,hg⟩ := Module.projective_lifting_property q (β.comp p) qt.onto
  refine ⟨reduce t _ (g.comp i),LinearMap.ext fun m => ?_⟩
  rw [compare_at,LinearMap.comp_apply,LinearMap.comp_apply,←cut]
  exact LinearMap.congr_fun hg (i m)

theorem annihilates (qt : Principal t q) (β : M →ₗ[R] B)
    (h : NullPower M t x) :
    ∃ n : ℕ, x^n • β ∈ LinearMap.range (compare M qt) := by
  obtain ⟨n,a,ha⟩ := h
  refine ⟨n,?_⟩
  have e : β.comp (x^n • (1 : Module.End R M) - t • a) = x^n • β := by
    apply LinearMap.ext
    intro m
    change β (x^n • m - t • a m) = x^n • β m
    rw [map_sub,map_smul,map_smul,qt.time,sub_zero]
  exact e ▸ via qt β _ ha

#print axioms via
#print axioms annihilates

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

