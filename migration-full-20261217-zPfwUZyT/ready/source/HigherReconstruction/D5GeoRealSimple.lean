import HigherReconstruction.D5GeoPreprojectiveInput

/-!
Real-simple uniqueness from the mixed Ext formula. In particular
we do not treat uniqueness as part of the root-membership criterion.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
open Moment Moment.Transfer Weyl

attribute [local instance] SimpleRep.add SimpleRep.field SimpleRep.action SimpleRep.tower
  SimpleRep.finite SimpleRep.simple

variable {b : Vec F} {D : Diagram b B} (p : Presented D)
  (euler : CBK F) (roots : Block.RootCondition F)
  (x : vdim D S=θ)
  [Module.Finite F S] [IsSimpleModule B S]

omit [IsSimpleModule B S] in
include p euler x in
theorem theta_pair (T : Type u) [AddCommGroup T] [Module F T] [Module B T]
    [IsScalarTower F B T] [Module.Finite F T] (y : vdim D T=θ) :
    Module.finrank F (ExtST F B S T) + 2 =
      Module.finrank F (S →ₗ[B] T) + Module.finrank F (T →ₗ[B] S) := by
  have h := euler D p S T
  rw [x,y,pair_sq,θ_square] at h
  omega

include p euler x roots in
theorem theta_rigid : Module.finrank F (ExtOne F B S)=0 := by
  have h := theta_pair p euler x S x
  rw [self_model,scalars_dim roots] at h
  omega

variable [CharZero F] (cb : CB F)
    (only : ∀ d, criterion b d ↔ d=θ)
include p cb only roots
theorem one_vector : vdim D S=θ :=
  (only _).mp ((cb inferInstance roots D p _).mpr ⟨⟨S⟩,rfl⟩)

include euler x in
theorem one_simple : UniqueSimple F B S := by
  intro T _ _ _ _ _ _
  exact iso_of_pair (theta_pair p euler x T (one_vector p roots cb only))

include euler in
theorem rigid_representation [Module.Finite F B] :
    ∃ Z : SimpleRep F B,
      UniqueSimple F B Z.carrier ∧ Module.finrank F (ExtOne F B Z.carrier)=0 ∧
      Function.Bijective (act F B Z.carrier) ∧
      Module.finrank F Z.carrier=7 ∧ vdim D Z.carrier 1=2 := by
  obtain ⟨Z,z⟩ := (cb inferInstance roots D p θ).mp ((only θ).mpr rfl)
  have u := one_simple p euler roots z cb only
  have d := theta_rigid p euler roots z
  have one : ∑ i, D.E i=1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using (show D.E 0+D.E 1+D.E 2+D.E 3+D.E 4=1 from p.one)
  refine ⟨Z,u,d,matrix roots u d,?_,?_⟩
  · rw [total D _ one,z,θ_sum]
  · rw [z]; rfl

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
