import HigherReconstruction.PeifferActualNodeBoothRightSummand31

/-! Cut the actual projective eΛ by the actual right e. The two cut maps
are the frozen exact corner functor applied to the genuine split maps.
The result is the original R, not the whole regular column R⊕M. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev ActualNodeBoothRightECut31 :=
  ↥((C (ground k).R (ground k).G).cutE (ActualNodeBoothRightE31 k))

def actualNodeBoothRightECutIncl31 :
    ActualNodeBoothRightECut31 k →ₗ[(ground k).R] ActualNodeBoothColumn31 k :=
  (C (ground k).R (ground k).G).cutMap (actualNodeBoothRightEIncl31 k)

def actualNodeBoothRightECutProj31 :
    ActualNodeBoothColumn31 k →ₗ[(ground k).R] ActualNodeBoothRightECut31 k :=
  (C (ground k).R (ground k).G).cutMap (actualNodeBoothRightEProj31 k)

theorem actualNodeBoothRightECut_proj_incl31 (x : ActualNodeBoothRightECut31 k) :
    actualNodeBoothRightECutProj31 k (actualNodeBoothRightECutIncl31 k x) = x :=
  Subtype.ext (actualNodeBoothRightE_proj_incl31 k x.val)

theorem actualNodeBoothRightECut_incl_proj31 (x : ActualNodeBoothColumn31 k) :
    actualNodeBoothRightECutIncl31 k (actualNodeBoothRightECutProj31 k x) =
      actualNodeBoothFreeIncl31 k (actualNodeBoothFreeProj31 k x) := by
  have q : actualNodeBoothRightECutIncl31 k (actualNodeBoothRightECutProj31 k x) =
      actualNodeBoothCutRegular31 k ((C (ground k).R (ground k).G).data k).e x :=
    Subtype.ext (actualNodeBoothRightE_incl_proj31 k x.val)
  exact q.trans (LinearMap.congr_fun (actualNodeBoothCutRegular_dataE31 k) x)

def actualNodeBoothRightECutEquiv31 :
    ActualNodeBoothRightECut31 k ≃ₗ[(ground k).R] (ground k).R where
  toFun := (actualNodeBoothFreeProj31 k).comp (actualNodeBoothRightECutIncl31 k)
  invFun := (actualNodeBoothRightECutProj31 k).comp (actualNodeBoothFreeIncl31 k)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    change actualNodeBoothRightECutProj31 k
      (actualNodeBoothFreeIncl31 k (actualNodeBoothFreeProj31 k
        (actualNodeBoothRightECutIncl31 k x))) = x
    rw [← actualNodeBoothRightECut_incl_proj31 k (actualNodeBoothRightECutIncl31 k x),
      actualNodeBoothRightECut_proj_incl31, actualNodeBoothRightECut_proj_incl31]
  right_inv r := by
    change actualNodeBoothFreeProj31 k (actualNodeBoothRightECutIncl31 k
      (actualNodeBoothRightECutProj31 k (actualNodeBoothFreeIncl31 k r))) = r
    have q (t : (ground k).R) : actualNodeBoothFreeProj31 k
        (actualNodeBoothFreeIncl31 k t) = t :=
      LinearMap.congr_fun (actualNodeBoothFreeProjIncl31 k) t
    rw [actualNodeBoothRightECut_incl_proj31, q, q]

theorem actualNodeBoothRightECut_finite31 :
    Module.Finite (ground k).R (ActualNodeBoothRightECut31 k) :=
  Module.Finite.of_surjective (actualNodeBoothRightECutEquiv31 k).symm.toLinearMap
    (actualNodeBoothRightECutEquiv31 k).symm.surjective

theorem actualNodeBoothRightECut_projective31 :
    Module.Projective (ground k).R (ActualNodeBoothRightECut31 k) := by
  letI : Module.Free (ground k).R (ActualNodeBoothRightECut31 k) :=
    Module.Free.of_equiv (actualNodeBoothRightECutEquiv31 k).symm
  infer_instance

#print axioms actualNodeBoothRightECut_proj_incl31
#print axioms actualNodeBoothRightECut_incl_proj31
#print axioms actualNodeBoothRightECutEquiv31
#print axioms actualNodeBoothRightECut_finite31
#print axioms actualNodeBoothRightECut_projective31
end HigherReconstruction.ResidueDual.Node
