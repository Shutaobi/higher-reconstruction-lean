import HigherReconstruction.HVDerivative

/-!
# A pointwise, finite factorization of every partial derivative acting on M
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open Singular Formal.V
open scoped Classical
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000



variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
  [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]

namespace Model
variable (U : Model c M)

include U in
theorem factor_partial (v : Formal.V) :
    ∃ (j : M →ₗ[Local.BaseRing c] (Fin U.m → Local.BaseRing c))
      (p : (Fin U.m → Local.BaseRing c) →ₗ[Local.BaseRing c] M),
      ∀ x, p (j x) = (Ideal.Quotient.mk (Local.equation c) (deriv v (H_c c))) • x := by
  obtain ⟨p,hp⟩ := (equation c).down (U.e.p.comp (diff v U.d.A))
  refine ⟨U.r.j,p,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := U.e.onto x
  rw [U.r.jp,hp,LinearMap.comp_apply]
  have h := congrArg U.e.p (homotopy v U.d a)
  rw [map_add,U.r.first,U.e.zero,add_zero,map_smul] at h
  rw [U.r.first]
  exact h.trans (IsScalarTower.algebraMap_smul (Local.BaseRing c) _ _).symm

include U in
theorem factors (v : Formal.V) : Factors (Local.BaseRing c) M
    (Ideal.Quotient.mk (Local.equation c) (deriv v (H_c c))) := by
  obtain ⟨j,p,hp⟩ := U.factor_partial v
  let e := (Equiv.ulift : ULift.{u} (Fin U.m) ≃ Fin U.m)
  refine ⟨ULift.{u} (Fin U.m),inferInstance,fun i => (LinearMap.proj (e i)).comp j,
    fun i => p (Pi.single (e i) 1),fun x => ?_⟩
  rw [e.sum_comp (fun i => (LinearMap.proj i).comp j x • p (Pi.single i 1)),← hp]
  calc
    _ = p (∑ i,Pi.single i (j x i)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.comp_apply,LinearMap.proj_apply,←map_smul]
      apply congrArg p
      funext l
      simp only [Pi.smul_apply,Pi.single_apply,smul_eq_mul]
      split <;> simp
    _ = _ := by rw [Finset.univ_sum_single]

#print axioms factor_partial
#print axioms factors
end Model

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction

