import HigherReconstruction.PeifferRegularScalar
import Mathlib.RingTheory.Noetherian.Orzech

/-! # Lifting a projected splitting modulo the regular variable -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {R B M N : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

namespace Variable
variable (d : Variable R B)

theorem onto_of_id [Module.Finite B M] (φ : M →ₗ[B] M)
    (near : ∀ x, d.π _ (φ x) = d.π _ x) : Function.Surjective φ := by
  let U := LinearMap.range φ
  let v := U.mkQ
  have z : (⊤ : Submodule B (M ⧸ U)) = ⊥ := by
    apply Module.Finite.fg_top.eq_bot_of_le_jacobson_smul
    rw [← Ideal.jacobson_bot]
    intro y _
    obtain ⟨x,rfl⟩ := (show Function.Surjective v from U.mkQ_surjective) y
    obtain ⟨a,e⟩ := (d.zero (x-φ x)).mp (by rw [map_sub,near,sub_self])
    have hφ : v (φ x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
    have he : d.x • v a = v x := by rw [← map_smul,e,map_sub,hφ,sub_zero]
    rw [← he]
    exact Submodule.smul_mem_smul d.jac (Submodule.mem_top (x:=v a))
  intro x
  have h : v x ∈ (⊥ : Submodule B (M ⧸ U)) := by rw [← z];exact Submodule.mem_top
  exact (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot B).mp h)

variable [Module R M] [IsScalarTower R B M] [Module R N] [IsScalarTower R B N]

theorem lift_split [Module.Finite B M] [IsNoetherianRing B] [Module.Projective B N]
    (i : M →ₗ[B] N) (r : d.Red N →ₗ[R] d.Red M)
    (ret : ∀ z, r (d.res i z) = z) :
    ∃ g : N →ₗ[B] M, ∀ x, g (i x) = x := by
  obtain ⟨b,hb⟩ := Module.projective_lifting_property (d.π M)
    ((d.extend r).comp (d.π N)) (d.onto _)
  let φ := b.comp i
  have near (x : M) : d.π _ (φ x) = d.π _ x :=
    (LinearMap.congr_fun hb (i x)).trans (ret (d.π _ x))
  have surj := d.onto_of_id φ near
  let e := LinearEquiv.ofBijective φ
    ⟨IsNoetherian.injective_of_surjective_endomorphism φ surj,surj⟩
  exact ⟨e.symm.toLinearMap.comp b,fun x => e.symm_apply_apply x⟩

#print axioms onto_of_id
#print axioms lift_split
end Variable
end HigherReconstruction.FiniteQuotient

