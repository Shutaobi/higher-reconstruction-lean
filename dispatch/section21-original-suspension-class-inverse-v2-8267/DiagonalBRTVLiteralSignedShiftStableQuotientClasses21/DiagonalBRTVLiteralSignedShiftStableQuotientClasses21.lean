import HigherReconstruction.DiagonalBRTVLiteralSignedShiftStableQuotients21
import HigherReconstruction.D5GeoStableHom

/-! Read the two actual comparison composites in the frozen
ordinary stable Hom quotients, rather than substituting equal
linear maps or an isomorphism of the two ordinary quotients. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls

private theorem quotientClass_eqOfFiniteProjective21
    {R X Y J : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup J] [Module R J]
    [Module.Projective R J] [Module.Finite R J]
    (f g : X →ₗ[R] Y) (i : X →ₗ[R] J) (p : J →ₗ[R] Y)
    (h : f-g = p.comp i) :
    (sNulls R X Y).mkQ f = (sNulls R X Y).mkQ g := by
  obtain ⟨n,a,b,_,_,hab⟩ := Module.Finite.exists_comp_eq_id_of_projective R J
  letI : Module.Free R (Fin n → R) := Module.Free.of_basis (Pi.basisFun R (Fin n))
  have hV : _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.Via (f-g) := by
    refine ⟨(Fin n → R),inferInstance,inferInstance,inferInstance,inferInstance,b.comp i,p.comp a,?_⟩
    intro z
    change p (a (b (i z))) = (f-g) z
    exact (congrArg (fun y : J => p y) (LinearMap.congr_fun hab (i z))).trans
      (LinearMap.congr_fun h.symm z)
  have hm : f-g ∈ sNulls R X Y := Submodule.subset_span hV
  have hz : (sNulls R X Y).mkQ (f-g) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShift_quotientComparisons_stableClass21
    (aAff : Affine F) (J' S' : Coh R) [Module.Projective R J'.M]
    (other : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (hv : ∀ x, v₀ (other.i x) = literalShiftInclR31 s Q.down x) :
    ∃ (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M) (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M) (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M),
      (∀ x, u₀ (literalShiftInclR31 s Q.down x) = other.i x) ∧
      (∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = other.p (u₀ z)) ∧
      (∀ z, β (other.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z)) ∧
      (sNulls R (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M).mkQ (β.comp α) = (sNulls R (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M).mkQ LinearMap.id ∧
      (sNulls R S'.M S'.M).mkQ (α.comp β) = (sNulls R S'.M S'.M).mkQ LinearMap.id := by
  obtain ⟨hJ,u₀,α,β,t,t',hu,hα,hβ,ht,ht'⟩ :=
    literalSignedShift_quotientsInverseModuloMiddles21 s Q aAff J' S' other v₀ hv
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M := hJ
  refine ⟨u₀,α,β,hu,hα,hβ,?_,?_⟩
  · exact quotientClass_eqOfFiniteProjective21 (β.comp α) LinearMap.id t
      (literalSignedShiftQuotientR21 s Q.down) ht
  · exact quotientClass_eqOfFiniteProjective21 (α.comp β) LinearMap.id t' other.p ht'

#print axioms literalSignedShift_quotientComparisons_stableClass21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
