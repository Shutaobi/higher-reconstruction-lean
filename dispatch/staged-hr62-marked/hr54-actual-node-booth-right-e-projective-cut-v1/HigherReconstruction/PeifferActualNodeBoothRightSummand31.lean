import HigherReconstruction.PeifferActualNodeBoothRegularCut31
import Mathlib.Algebra.Module.Projective

/-! The right projective eΛ of the completed node, inside the actual right
regular Λ. We store right modules as left modules over Λᵐᵒᵖ. The projection
is literal left multiplication by the same word idempotent, not right
multiplication by e. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open FiniteQuotient.Standard MulOpposite
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev ActualNodeBoothRightRegular31 := (ActualNodeBoothLambda31 k)ᵐᵒᵖ

abbrev actualNodeBoothRightEIdem31 :
    Module.End (ActualNodeBoothRightRegular31 k) (ActualNodeBoothRightRegular31 k) :=
  actualNodeBoothRegularLeft31 k ((C (ground k).R (ground k).G).data k).e

def actualNodeBoothRightESub31 : Submodule (ActualNodeBoothRightRegular31 k)
    (ActualNodeBoothRightRegular31 k) :=
  LinearMap.range (actualNodeBoothRightEIdem31 k)

abbrev ActualNodeBoothRightE31 := ↥(actualNodeBoothRightESub31 k)

def actualNodeBoothRightEIncl31 :
    ActualNodeBoothRightE31 k →ₗ[ActualNodeBoothRightRegular31 k] ActualNodeBoothRightRegular31 k :=
  (actualNodeBoothRightESub31 k).subtype

def actualNodeBoothRightEProj31 :
    ActualNodeBoothRightRegular31 k →ₗ[ActualNodeBoothRightRegular31 k] ActualNodeBoothRightE31 k :=
  (actualNodeBoothRightEIdem31 k).codRestrict (actualNodeBoothRightESub31 k) (fun t => ⟨t,rfl⟩)

private theorem actualNodeBoothRightEIdem_sq31 (x : ActualNodeBoothRightRegular31 k) :
    actualNodeBoothRightEIdem31 k (actualNodeBoothRightEIdem31 k x) =
      actualNodeBoothRightEIdem31 k x := by
  let c := C (ground k).R (ground k).G
  change (x * op c.e) * op c.e = x * op c.e
  rw [mul_assoc, ← op_mul, c.e_idem]

theorem actualNodeBoothRightE_proj_incl31 (x : ActualNodeBoothRightE31 k) :
    actualNodeBoothRightEProj31 k (actualNodeBoothRightEIncl31 k x) = x := by
  obtain ⟨y,hy⟩ := x.property
  apply Subtype.ext
  change actualNodeBoothRightEIdem31 k x.val = x.val
  rw [← hy]
  exact actualNodeBoothRightEIdem_sq31 k y

theorem actualNodeBoothRightE_incl_proj31 (x : ActualNodeBoothRightRegular31 k) :
    actualNodeBoothRightEIncl31 k (actualNodeBoothRightEProj31 k x) =
      actualNodeBoothRightEIdem31 k x := rfl

theorem actualNodeBoothRightE_finite31 :
    Module.Finite (ActualNodeBoothRightRegular31 k) (ActualNodeBoothRightE31 k) :=
  Module.Finite.of_surjective (actualNodeBoothRightEProj31 k)
    (fun x => ⟨x.val, actualNodeBoothRightE_proj_incl31 k x⟩)

theorem actualNodeBoothRightE_projective31 :
    Module.Projective (ActualNodeBoothRightRegular31 k) (ActualNodeBoothRightE31 k) :=
  Module.Projective.of_split (actualNodeBoothRightEIncl31 k) (actualNodeBoothRightEProj31 k)
    (LinearMap.ext (actualNodeBoothRightE_proj_incl31 k))

instance actualNodeBoothRightE_baseModule31 : Module (ground k).R (ActualNodeBoothRightE31 k) :=
  inferInstanceAs (Module (ground k).R
    ↥((actualNodeBoothRightESub31 k).restrictScalars (ground k).R))

instance actualNodeBoothRightE_baseTower31 :
    IsScalarTower (ground k).R (ActualNodeBoothRightRegular31 k) (ActualNodeBoothRightE31 k) where
  smul_assoc r a x := Subtype.ext (smul_assoc r a x.val)

#print axioms actualNodeBoothRightE_proj_incl31
#print axioms actualNodeBoothRightE_incl_proj31
#print axioms actualNodeBoothRightE_finite31
#print axioms actualNodeBoothRightE_projective31
#print axioms actualNodeBoothRightE_baseTower31
end HigherReconstruction.ResidueDual.Node
