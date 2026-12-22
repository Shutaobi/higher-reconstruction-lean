import HigherReconstruction.PeifferOmegaTransport

/-! # End over Aᵉ as an actual k-algebra

No hypothesis on the spectrum of the centre or on a choice of φ is used.
The underlying subalgebra of End_k is cut out by both action equalities.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]



section End
variable {A Z M : Type u} [Ring A] [Algebra k A] [CommRing Z]
  [AddCommGroup M] [Module k M] [Module Z M]

def bimoduleEnd (a : FixedPhi.Actions k Z A M) : Subalgebra k (Module.End k M) where
  carrier := { f | (∀ x m, f (a.L x m) = a.L x (f m)) ∧ (∀ m x, f (a.R m x) = a.R (f m) x) }
  zero_mem' := by
    constructor
    · intro x m
      rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
    · intro m x
      rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x m
      rw [LinearMap.add_apply,LinearMap.add_apply,hf.1,hg.1,map_add]
    · intro m x
      rw [LinearMap.add_apply,LinearMap.add_apply,hf.2,hg.2,map_add,LinearMap.add_apply]
  mul_mem' := by
    intro f g hf hg
    constructor
    · intro x m
      rw [Module.End.mul_apply,Module.End.mul_apply,hg.1,hf.1]
    · intro m x
      rw [Module.End.mul_apply,Module.End.mul_apply,hg.2,hf.2]
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    constructor
    · intro x m
      rw [LinearMap.smul_apply,LinearMap.smul_apply,Module.End.one_apply,Module.End.one_apply,map_smul]
    · intro m x
      rw [LinearMap.smul_apply,LinearMap.smul_apply,Module.End.one_apply,Module.End.one_apply,
        map_smul,LinearMap.smul_apply]

end End

namespace Parameter
variable {A : Type u} [Ring A] [Algebra k A] [Algebra k R] [IsScalarTower k (O k) R]
  (F : Parameter k A R)

def centralScalar (c : Subalgebra.center k R) : bimoduleEnd F.actions :=
  ⟨Omega.left c.val, fun x m => (F.actions.L_c (⟨c.val,c.property⟩ : Subring.center R) x m).symm,
    fun m x => (F.actions.R_c (⟨c.val,c.property⟩ : Subring.center R) m x).symm⟩

theorem centralScalar_apply (c : Subalgebra.center k R) (m : Omega k R) :
    (F.centralScalar c).val m = (⟨c.val,c.property⟩ : Subring.center R) • m := rfl

def centreHom : Subalgebra.center k R →ₐ[k] bimoduleEnd F.actions where
  toFun := F.centralScalar
  map_zero' := Subtype.ext (LinearMap.ext Omega.left_zero)
  map_one' := Subtype.ext (LinearMap.ext Omega.left_one)
  map_mul' c d := Subtype.ext (LinearMap.ext (Omega.left_mul c.val d.val))
  map_add' c d := Subtype.ext (LinearMap.ext (Omega.left_add c.val d.val))
  commutes' := by
    intro t
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change Omega.left (t • (1:R)) x = t • x
    rw [Omega.left_smul,Omega.left_one]

theorem centre_bijective : Function.Bijective F.centreHom := by
  constructor
  · intro c d e
    have h := F.dualFrame.faithful (⟨c.val,c.property⟩ : Subring.center R)
      (⟨d.val,d.property⟩ : Subring.center R) (fun x => congrArg (fun f => f.val x) e)
    exact Subtype.ext (congrArg Subtype.val h)
  · intro f
    obtain ⟨c,h,_⟩ := F.dualFrame.unique_scalar f.val.toAddMonoidHom f.property.1 f.property.2
    exact ⟨⟨c.val,c.property⟩, Subtype.ext (LinearMap.ext (fun x => (h x).symm))⟩

def endIso : bimoduleEnd F.actions ≃ₐ[k] Subalgebra.center k R :=
  (AlgEquiv.ofBijective F.centreHom F.centre_bijective).symm

theorem endIso_apply (f : bimoduleEnd F.actions) (x : Omega k R) :
    f.val x = Omega.left (F.endIso f).val x := by
  exact congrArg (fun g : bimoduleEnd F.actions => g.val x) (F.endIso.symm_apply_apply f).symm

#print axioms endIso
#print axioms endIso_apply
end Parameter
end HigherReconstruction.ResidueDual

