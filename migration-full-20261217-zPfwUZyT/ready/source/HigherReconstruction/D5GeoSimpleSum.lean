import HigherReconstruction.D5GeoSimpleLift

/-!
Split a finite direct sum quotient by lifting its individual summands.
No semisimplicity or projectivity hypothesis on the algebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
variable {M Q : Type u}
    [AddCommGroup M] [Module F M] [Module B M] [IsScalarTower F B M]
    [AddCommGroup Q] [Module F Q] [Module B Q] [IsScalarTower F B Q]
    (i : S →ₗ[B] M) (p : M →ₗ[B] Q) (u : S →ₗ[B] Q)
    (mono : Function.Injective i) (epi : Function.Surjective p)
    (ex : ∀ m, p m=0 ↔ ∃ x, i x=m)

include mono ex epi in
theorem split_sum [Module.Finite F B] [Module.Finite F S]
    (dim : Module.finrank F (ExtOne F B S)=0)
    {ι : Type u} [Fintype ι] (q : (ι → S) ≃ₗ[B] Q) :
    Nonempty ((Option ι → S) ≃ₗ[B] M) := by
  classical
  choose v hv using fun a : ι => lift_simple i p
    (q.toLinearMap.comp (LinearMap.single B (fun _ => S) a)) mono epi ex dim
  let l : (ι → S) →ₗ[B] M := ∑ a, (v a).comp (LinearMap.proj a)
  have hl (x : ι → S) : p (l x)=q x := by
    dsimp only [l]
    rw [LinearMap.sum_apply,map_sum]
    calc
      _ = ∑ a, q (Pi.single a (x a)) := Finset.sum_congr rfl fun a _ => hv a (x a)
      _ = _ := by rw [← map_sum,Finset.univ_sum_single]
  let w : S × (ι → S) →ₗ[B] M := i.coprod l
  have inj : Function.Injective w := by
    apply (injective_iff_map_eq_zero w).mpr
    rintro ⟨a,x⟩ h
    change i a + l x=0 at h
    have e := congrArg p h
    rw [map_add,(ex _).mpr ⟨_,rfl⟩,zero_add,hl,map_zero] at e
    have hx := q.injective (e.trans (map_zero q).symm)
    subst x
    rw [map_zero,add_zero] at h
    have ha := mono (h.trans (map_zero i).symm)
    subst a
    rfl
  have surj : Function.Surjective w := by
    intro m
    obtain ⟨x,hx⟩ := q.surjective (p m)
    obtain ⟨a,ha⟩ := (ex (m-l x)).mp (by rw [map_sub,hl,hx,sub_self])
    exact ⟨(a,x),show i a + l x=m by rw [ha,sub_add_cancel]⟩
  exact ⟨(LinearEquiv.piOptionEquivProd (M:=fun _ : Option ι => S) B).trans
    (LinearEquiv.ofBijective w ⟨inj,surj⟩)⟩

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
