import HigherReconstruction.FASequence
import Mathlib.Algebra.Module.Torsion
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# A finite local endomorphism equal to the identity on the closed fibre is invertible
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]


variable [IsLocalRing R] [Module.Finite R M]

abbrev fibre (R M : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] :=
  M ⧸ (maximalIdeal R) • (⊤ : Submodule R M)

def close (R M : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] :
    M →ₗ[R] fibre R M := ((maximalIdeal R) • (⊤ : Submodule R M)).mkQ

theorem onto_mod (a : M →ₗ[R] M) (h : ∀ x, close R M (a x) = close R M x) :
    Function.Surjective a := by
  let J := LinearMap.range a
  let H := (⊤ : Submodule R (M ⧸ J))
  have he : H ≤ (maximalIdeal R) • H := by
    intro y _
    obtain ⟨x,rfl⟩ := J.mkQ_surjective y
    have hx : x - a x ∈ (maximalIdeal R) • (⊤ : Submodule R M) :=
      (Submodule.Quotient.eq _).mp (h x).symm
    have hx' : J.mkQ (x - a x) = J.mkQ x := by
      have hz : J.mkQ (a x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
      rw [map_sub,hz,sub_zero]
    rw [←hx']
    exact Submodule.smul_induction_on (p:=fun t => J.mkQ t ∈ maximalIdeal R • H) hx
      (fun r hr n _ => by dsimp only; rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top)
      (fun x y hx hy => by dsimp only; rw [map_add]; exact Submodule.add_mem _ hx hy)
  obtain ⟨r,hr,hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (maximalIdeal R) H Module.Finite.fg_top he
  have hu : IsUnit (1-r) := (isUnit_or_isUnit_one_sub_self r).resolve_left hr
  intro x
  have hz : J.mkQ x = 0 := by
    apply hu.smul_bijective.1
    dsimp only
    rw [sub_smul,one_smul,hh _ Submodule.mem_top,sub_self,smul_zero]
  exact (Submodule.Quotient.mk_eq_zero J).mp hz

theorem auto_mod [IsNoetherianRing R] (a : M →ₗ[R] M)
    (h : ∀ x, close R M (a x) = close R M x) : Function.Bijective a :=
  ⟨IsNoetherian.injective_of_surjective_endomorphism a (onto_mod a h),onto_mod a h⟩

#print axioms onto_mod
#print axioms auto_mod
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

