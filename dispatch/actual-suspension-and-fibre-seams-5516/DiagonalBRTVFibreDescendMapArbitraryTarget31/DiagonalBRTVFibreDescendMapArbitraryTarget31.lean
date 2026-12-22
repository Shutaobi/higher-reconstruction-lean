import HigherReconstruction.DiagonalBRTVDescend

/-! Restrict an R-linear map out of the originally descended
module, and recover an R-linear map into an arbitrary honest
R-module. These maps fix the function and the original π,
including the target scalar restriction used for pushouts. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F)
variable {U M : Type u} [AddCommGroup U] [Module (P k I) U] [AddCommGroup M] [Module R M]
variable (a : ∀ x : U, F • x=0)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def restrictOriginalDescendedMap31
    (g : letI : Module R U := s.descend a
         U →ₗ[R] M) :
    letI : Module (P k I) M := Module.compHom M s.π.toRingHom
    U →ₗ[P k I] M := by
  letI : Module R U := s.descend a
  letI : Module (P k I) M := Module.compHom M s.π.toRingHom
  refine { toFun := g, map_add' := map_add g, map_smul' := ?_ }
  intro p x
  change g (p • x) = s.π p • g x
  exact (congrArg g (s.descended a p x).symm).trans (map_smul g (s.π p) x)

def fromOriginalRestrictedMap31
    (g : letI : Module (P k I) M := Module.compHom M s.π.toRingHom
         U →ₗ[P k I] M) :
    letI : Module R U := s.descend a
    U →ₗ[R] M := by
  letI : Module R U := s.descend a
  letI : Module (P k I) M := Module.compHom M s.π.toRingHom
  refine { toFun := g, map_add' := map_add g, map_smul' := ?_ }
  intro r x
  obtain ⟨p,rfl⟩ := s.onto r
  change g (s.act (s.π p) x) = s.π p • g x
  rw [s.act_eq a p x]
  exact map_smul g p x

theorem restrictOriginalDescendedMap_apply31
    (g : letI : Module R U := s.descend a
         U →ₗ[R] M) (x : U) :
    restrictOriginalDescendedMap31 s a g x=g x := rfl

theorem fromOriginalRestrictedMap_apply31
    (g : letI : Module (P k I) M := Module.compHom M s.π.toRingHom
         U →ₗ[P k I] M) (x : U) :
    fromOriginalRestrictedMap31 s a g x=g x := rfl

#print axioms restrictOriginalDescendedMap31
#print axioms fromOriginalRestrictedMap31
#print axioms restrictOriginalDescendedMap_apply31
#print axioms fromOriginalRestrictedMap_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
