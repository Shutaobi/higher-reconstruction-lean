import HigherReconstruction.PeifferKoszulSkew

/-! # Right-skew projectivity and intertwiners -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ F : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ] {r : Reflection k S} {W : IdempotentWords k Λ}
  [AddCommGroup F] [Module k F] [Module S F]

namespace Auslander
variable (Y : Auslander W r) (t : Semi r F)

theorem coeff_scalar (c : k) : Y.coefficients (algebraMap k S c) = algebraMap k Λᵐᵒᵖ c := by
  change op (Y.j (algebraMap k S c)) = op (algebraMap k Λ c)
  rw [Y.j.commutes]

theorem skewTower [IsScalarTower k S F] :
    letI := Y.skewAction t
    IsScalarTower k Λᵐᵒᵖ F := by
  letI := Y.skewAction t
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change Y.acting t (algebraMap k Λᵐᵒᵖ c) x = c • x
  rw [←Y.coeff_scalar,Y.acting_coeff,IsScalarTower.algebraMap_smul]

theorem skewProjective [NeZero (2:k)] [p : Module.Projective S F] :
    letI := Y.skewAction t
    Module.Projective Λᵐᵒᵖ F := by
  let e := (inferInstance : Module S F)
  letI := Y.skewAction t
  refine Y.skewPair.up F ?_
  have q : Restriction.scalars Y.coefficients F = e :=
    Module.ext' _ _ (fun a x => Y.acting_coeff t a x)
  rw [q]
  exact p

variable {G : Type u} [AddCommGroup G] [Module k G] [Module S G]
  (u : Semi r G)

def equivariant (f : F →ₗ[S] G) (comm : ∀ x, f (t.τ x) = u.τ (f x)) :
    letI := Y.skewAction t
    letI := Y.skewAction u
    F →ₗ[Λᵐᵒᵖ] G := by
  letI := Y.skewAction t
  letI := Y.skewAction u
  exact {
    toFun := f
    map_add' := map_add _
    map_smul' := by
      intro b x
      obtain ⟨⟨a,c⟩,rfl⟩ := Y.opPair.surjective b
      change f (Y.acting t (Y.opPair (a,c)) x) = Y.acting u (Y.opPair (a,c)) (f x)
      rw [acting_pair,acting_pair,map_add,map_smul,map_smul,comm] }

variable {H : Type u} [AddCommGroup H] [Module Λᵐᵒᵖ H]

def towards (f : F →+ H)
    (linear : ∀ a x, f (a • x) = Y.coefficients a • f x)
    (comm : ∀ x, f (t.τ x) = op Y.z • f x) :
    letI := Y.skewAction t
    F →ₗ[Λᵐᵒᵖ] H := by
  letI := Y.skewAction t
  exact {
    toFun := f
    map_add' := map_add _
    map_smul' := by
      intro b x
      obtain ⟨⟨a,c⟩,rfl⟩ := Y.opPair.surjective b
      change f (Y.acting t (Y.opPair (a,c)) x) =
        (Y.coefficients a+Y.coefficients c*op Y.z) • f x
      rw [acting_pair,map_add,linear,linear,comm,add_smul,mul_smul] }

#print axioms skewTower
#print axioms skewProjective
#print axioms equivariant
#print axioms towards
end Auslander
end HigherReconstruction.ResidueDual.Node
