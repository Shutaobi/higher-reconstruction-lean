import HigherReconstruction.IHCore

/-!
# Use injectivity once to extend the identity away from a maximal disjoint submodule
-/
noncomputable section
namespace HigherReconstruction.Matlis.Hull
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 35000
variable {k R D : Type u} [Field k] [CommRing R] [Algebra k R] [AddCommGroup D] [Module R D]


variable {P L : Submodule R D} {g : D →ₗ[R] D}

theorem project [Module.Injective R D] (e : Disjoint L P) :
    ∃ g : D →ₗ[R] D, (∀ x ∈ P, g x = x) ∧ ∀ x ∈ L, g x = 0 := by
  let i := L.mkQ.comp P.subtype
  have inj : Function.Injective i := by
    intro x y h
    apply sub_eq_zero.mp
    have z : i (x - y) = 0 := by rw [map_sub,h,sub_self]
    have l : (x-y).val ∈ L := (Submodule.Quotient.mk_eq_zero _).mp z
    exact Subtype.ext (Submodule.disjoint_def.mp e _ l (x-y).property)
  obtain ⟨b,hb⟩ := Module.Injective.out i inj P.subtype
  refine ⟨b.comp L.mkQ,fun x hx => hb ⟨x,hx⟩,fun x hx => ?_⟩
  change b (L.mkQ x) = 0
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]

theorem meets (d : Maximal (fun N => Disjoint N P) L)
    (fix : ∀ x ∈ P, g x = x) (kill : ∀ x ∈ L, g x = 0)
    (x : D) (nz : g x ≠ 0) : ∃ a : R, a • g x ∈ P ∧ a • g x ≠ 0 := by
  by_contra! bad
  have dis : Disjoint (L ⊔ Submodule.span R {x}) P := by
    apply Submodule.disjoint_def.mpr
    intro y hy hp
    obtain ⟨l,hl,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have e := fix _ hp
    rw [map_add,kill l hl,zero_add,map_smul] at e
    exact e.symm.trans (bad a (e.symm ▸ hp))
  have h : x ∈ L := d.2 dis le_sup_left
    (show x ∈ L ⊔ Submodule.span R {x} from (show Submodule.span R {x} ≤ L ⊔ Submodule.span R {x} from le_sup_right) (Submodule.subset_span (Set.mem_singleton x)))
  exact nz (kill _ h)

#print axioms project
#print axioms meets

end HigherReconstruction.Matlis.Hull

