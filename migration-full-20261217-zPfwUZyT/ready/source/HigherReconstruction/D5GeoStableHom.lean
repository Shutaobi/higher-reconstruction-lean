import HigherReconstruction.GVKernel

/-!
Stable Hom for different modules and the actual Hom-cokernel. In a
dual-exact finite free slice, the restrictions from the middle term
are exactly the maps factoring through any finite free module.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

namespace Through
variable {K R M N P X : Type u} [Field K] [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]

def Via (x : M →ₗ[R] N) : Prop :=
  ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P)
    (_ : Module.Free R P) (_ : Module.Finite R P)
    (a : M →ₗ[R] P) (b : P →ₗ[R] N), ∀ z, b (a z)=x z

theorem via_end (x : Module.End R M) : Via x ↔ ViaFree x := Iff.rfl

def nulls (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] : Submodule R (M →ₗ[R] N) :=
  Submodule.span R {x | Via x}

abbrev StableHom (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] := (M →ₗ[R] N) ⧸ nulls R M N

def restrict (N : Type u) [AddCommGroup N] [Module R N] (j : M →ₗ[R] P) :
    (P →ₗ[R] N) →ₗ[R] (M →ₗ[R] N) where
  toFun v := v.comp j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev HomCoker (N : Type u) [AddCommGroup N] [Module R N] (j : M →ₗ[R] P) :=
  (M →ₗ[R] N) ⧸ LinearMap.range (restrict N j)

variable (e : Slice R M P X) (h : e.Extends R)

theorem range_iff [Module.Free R P] [Module.Finite R P] (h : e.Extends R)
    (x : M →ₗ[R] N) : x ∈ LinearMap.range (restrict N e.i) ↔ Via x := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨P,inferInstance,inferInstance,inferInstance,inferInstance,e.i,v,fun _ => rfl⟩
  · rintro ⟨Q,_,_,_,_,a,b,ab⟩
    obtain ⟨l,hl⟩ := e.proj h a
    exact ⟨b.comp l,LinearMap.ext fun z => by
      change b (l (e.i z))=x z
      rw [hl,ab]⟩

include h in
theorem nulls_eq [Module.Free R P] [Module.Finite R P] (N : Type u)
    [AddCommGroup N] [Module R N] :
    nulls R M N=LinearMap.range (restrict N e.i) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun x hx => (range_iff e h x).mpr hx
  · exact fun x hx => Submodule.subset_span ((range_iff e h x).mp hx)

include h in
theorem nulls_iff [Module.Free R P] [Module.Finite R P] (x : M →ₗ[R] N) :
    x ∈ nulls R M N ↔ Via x := by rw [nulls_eq e h N,range_iff e h]

def toCoker [Module.Free R P] [Module.Finite R P] (h : e.Extends R) (N : Type u)
    [AddCommGroup N] [Module R N] : StableHom R M N ≃ₗ[R] HomCoker N e.i :=
  Submodule.quotEquivOfEq _ _ (nulls_eq e h N)

theorem toCoker_apply [Module.Free R P] [Module.Finite R P] (h : e.Extends R)
    (a : M →ₗ[R] N) : toCoker e h N ((nulls R M N).mkQ a) =
      (LinearMap.range (restrict N e.i)).mkQ a := rfl


end Through
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
