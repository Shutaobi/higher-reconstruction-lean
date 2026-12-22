import HigherReconstruction.GVStable

/-!
# Two finite free presentations of the same module have stably isomorphic kernels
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



namespace StablePair
variable (A : Slice R N P M) (B : Slice R L Q M)

/-- A lift of the identity on M gives a map of kernels. -/
theorem lift [Module.Free R P] :
    ∃ (u : P →ₗ[R] Q) (a : N →ₗ[R] L),
      (∀ y, B.p (u y) = A.p y) ∧ ∀ x, B.i (a x) = u (A.i x) := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property B.p A.p B.onto
  have h (y : P) : B.p (u y) = A.p y := LinearMap.congr_fun hu y
  obtain ⟨a,ha⟩ := B.factor (u.comp A.i) (fun x => by rw [LinearMap.comp_apply,h,A.zero])
  exact ⟨u,a,h,ha⟩

theorem composite [Module.Free R P] [Module.Finite R P]
    (u : P →ₗ[R] Q) (a : N →ₗ[R] L) (v : Q →ₗ[R] P) (b : L →ₗ[R] N)
    (hu : ∀ y, B.p (u y) = A.p y) (ha : ∀ x, B.i (a x) = u (A.i x))
    (hv : ∀ y, A.p (v y) = B.p y) (hb : ∀ x, A.i (b x) = v (B.i x)) :
    ViaFree (b.comp a - LinearMap.id) := by
  obtain ⟨w,hw⟩ := A.factor (v.comp u - LinearMap.id) (fun y => by
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,map_sub,hv,hu,sub_self])
  refine ⟨P,inferInstance,inferInstance,inferInstance,inferInstance,A.i,w,?_⟩
  intro x
  apply A.inj
  rw [hw,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.id_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,map_sub,hb,ha]

include A B in
theorem kernels [Module.Free R P] [Module.Finite R P]
    [Module.Free R Q] [Module.Finite R Q] : Nonempty (StablePair R N L) := by
  obtain ⟨u,a,hu,ha⟩ := lift A B
  obtain ⟨v,b,hv,hb⟩ := lift B A
  exact ⟨⟨a,b,composite A B u a v b hu ha hv hb,composite B A v b u a hv hb hu ha⟩⟩

#print axioms kernels
end StablePair

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

