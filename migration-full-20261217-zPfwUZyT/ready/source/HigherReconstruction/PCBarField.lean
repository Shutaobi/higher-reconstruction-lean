import HigherReconstruction.PCBarComplex
import HigherReconstruction.PCConeTransfer

/-!
# The field-completed two-sided complex, without coordinates

Completed terms are indexed by ALL pairs of open k-subspaces. Its
differential is the unique one with the specified signed finite faces.
The comparison is induced by the literal canonical tensor map.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarSplitCoordinates
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)

open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex

abbrev JetComplex (q : ℕ) : Type u := TwoLimit k R N M I q

def jetMap : ChainMap (Two k R N M) (JetComplex k R N M I) (diff k R N M) (diffLimit k R N M I) where
  f := completeTwo k R N M I
  comm := completeTwo_diff k R N M I

def completedFaces (q : ℕ) : TwoK k R N M I (q+1) →ₗ[k] TwoK k R N M I q :=
  (twoEquiv k R N M I q).symm.toLinearMap.comp
    ((diffLimit k R N M I q).comp (twoEquiv k R N M I (q+1)).toLinearMap)

theorem faces_chart (q : ℕ) (x : TwoK k R N M I (q+1)) :
    twoEquiv k R N M I q (completedFaces k R N M I q x) =
      diffLimit k R N M I q (twoEquiv k R N M I (q+1) x) :=
  (twoEquiv k R N M I q).apply_symm_apply _

theorem faces_unique (q : ℕ) (u : TwoK k R N M I (q+1) →ₗ[k] TwoK k R N M I q)
    (h : ∀ x n, (twoEquiv k R N M I q (u x)).val n =
      finiteDiff k R N M I q n ((twoEquiv k R N M I (q+1) x).val n)) :
    u = completedFaces k R N M I q := by
  apply LinearMap.ext; intro x
  apply (twoEquiv k R N M I q).injective
  rw [faces_chart]
  exact Subtype.ext (funext (h x))

theorem faces_continuous (q : ℕ) :
    @Continuous _ _ (fieldTop k R N M I (q+1)) (fieldTop k R N M I q)
      (completedFaces k R N M I q) := by
  letI (n : ℕ) := fieldTop k R N M I n
  letI (n : ℕ) := levelTop k R N M I n
  exact (Chart.inverse_continuous (leftChart k R N I q) (moduleChart k R M I)).comp
    ((diffLimit_continuous k R N M I q).comp
      (Chart.limit_continuous (leftChart k R N I (q+1)) (moduleChart k R M I)))

theorem faces_sq (q : ℕ) (x : TwoK k R N M I (q+2)) :
    completedFaces k R N M I q (completedFaces k R N M I (q+1) x) = 0 := by
  apply (twoEquiv k R N M I q).injective
  rw [faces_chart,faces_chart,diffLimit_sq,map_zero]

def barCompletion (q : ℕ) : Two k R N M q →ₗ[k] TwoK k R N M I q :=
  (canonical (leftChart k R N I q).basis (moduleChart k R M I).basis).comp
    ((CompletedBarAdicTower.compare k R N I q).rTensor M)

theorem completion_chart (q : ℕ) (x : Two k R N M q) :
    twoEquiv k R N M I q (barCompletion k R N M I q x) = completeTwo k R N M I q x := rfl

def barMap : ChainMap (Two k R N M) (TwoK k R N M I) (diff k R N M) (completedFaces k R N M I) where
  f := barCompletion k R N M I
  comm q x := by
    apply (twoEquiv k R N M I q).injective
    rw [faces_chart,completion_chart,completion_chart,completeTwo_diff]

theorem cone_from_jets
    (h : Acyclic (Cone (Two k R N M) (JetComplex k R N M I)) (coneD (jetMap k R N M I))) :
    Acyclic (Cone (Two k R N M) (TwoK k R N M I)) (coneD (barMap k R N M I)) := by
  refine Transfer.cone_transfer (jetMap k R N M I) (barMap k R N M I)
    (fun q => AddEquiv.refl (Two k R N M q)) (fun q => (twoEquiv k R N M I q).symm.toAddEquiv)
    (fun _ _ => rfl) ?_ ?_ h
  · intro q x
    apply (twoEquiv k R N M I q).injective
    change twoEquiv k R N M I q ((twoEquiv k R N M I q).symm _) =
      twoEquiv k R N M I q (completedFaces k R N M I q ((twoEquiv k R N M I (q+1)).symm x))
    rw [LinearEquiv.apply_symm_apply,faces_chart,LinearEquiv.apply_symm_apply]
  · intro q x
    exact (twoEquiv k R N M I q).symm_apply_apply (barCompletion k R N M I q x)

#print axioms faces_unique
#print axioms faces_continuous
#print axioms faces_sq
#print axioms barMap
#print axioms cone_from_jets
end HigherReconstruction.PCTensor.Bar

