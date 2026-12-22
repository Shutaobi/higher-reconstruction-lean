import HigherReconstruction.PCPairing
import HigherReconstruction.PCAppend
import HigherReconstruction.PCBarTheorem

/-!
# The right vertical arrow in the comparison diagram

The common augmentation target L is an actual complete finite module.
The completed multiplication is obtained by descending the pairing
at every jet and taking the inverse limit. Thus the triangle commutes
by construction AND the augmentation kills the actual two-sided faces.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Pairing
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Pointwise
universe u
variable (k : Type u) [Field k] {R N M L : Type u}
  [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [AddCommGroup L] [Module k L] [Module R L] [IsScalarTower k R L]
variable (I : Ideal R) (p : N →ₗ[R] M →ₗ[R] L)

open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic

def limitPairing : TwoLimit k R N M I 0 →ₗ[k] Complete k R L I 0 where
  toFun x := ⟨fun n => reduced k I p n (x.val n),fun n =>
    (reduced_down k I p n (x.val (n+1))).trans (congrArg (reduced k I p n) (x.property n))⟩
  map_add' _ _ := Subtype.ext (funext fun n => map_add (reduced k I p n) _ _)
  map_smul' c _ := Subtype.ext (funext fun n => map_smul (reduced k I p n) c _)

section CompleteTarget
variable [IsAdicComplete I L]

def extended : TwoK k R N M I 0 →ₗ[k] L :=
  (completeAugmentation k R L I).symm.toLinearMap.comp
    ((limitPairing k I p).comp (twoEquiv k R N M I 0).toLinearMap)

theorem extended_jet (x : TwoK k R N M I 0) (n : ℕ) :
    moduleMk k R L I n (extended k I p x) =
      reduced k I p n ((twoEquiv k R N M I 0 x).val n) :=
  congrArg (fun v : Complete k R L I 0 => v.val n)
    ((completeAugmentation k R L I).apply_symm_apply
      (limitPairing k I p (twoEquiv k R N M I 0 x)))

theorem extended_continuous :
    @Continuous _ _ (fieldTop k R N M I 0) (adicBasis I L).topology (extended k I p) := by
  rw [module_topology k R L I,Chart.topology_eq]
  apply point_factor
  intro n
  let C := leftChart k R N I 0
  let D := moduleChart k R M I
  exact ⟨diag C.basis D.basis n,fun y => reduced k I p n (Chart.fibers C D n y),
    fun x => extended_jet k I p x n⟩

theorem commutes (x : Two k R N M 0) :
    extended k I p ((barMap k R N M I).f 0 x) = linear k p x := by
  apply (completeAugmentation k R L I).injective
  apply Subtype.ext;funext n
  change moduleMk k R L I n (extended k I p (barCompletion k R N M I 0 x)) = _
  rw [extended_jet,completion_chart,completeTwo_eval]
  exact reduce_natural k I p n x

theorem extended_diff (x : TwoK k R N M I 1) :
    extended k I p (completedFaces k R N M I 0 x) = 0 := by
  apply (completeAugmentation k R L I).injective
  rw [map_zero]
  apply Subtype.ext;funext n
  change moduleMk k R L I n (extended k I p (completedFaces k R N M I 0 x)) = 0
  rw [extended_jet,faces_chart,diffLimit_eval,reduced_diff]

abbrev comparison := Append.extend (linear k p) (extended k I p) (barMap k R N M I) (commutes k I p)

theorem ordinary_sq (q : ℕ) (x : Append.Term L (Two k R N M) (q+2)) :
    Append.differential (diff k R N M) (linear k p) q
      (Append.differential (diff k R N M) (linear k p) (q+1) x) = 0 :=
  Append.square _ _ (linear_diff k p) (diff_sq k R N M) q x

theorem completed_sq (q : ℕ) (x : Append.Term L (TwoK k R N M I) (q+2)) :
    Append.differential (completedFaces k R N M I) (extended k I p) q
      (Append.differential (completedFaces k R N M I) (extended k I p) (q+1) x) = 0 :=
  Append.square _ _ (extended_diff k I p) (faces_sq k R N M I) q x

variable [IsNoetherianRing R] [IsAdicComplete I R] [FiniteDimensional k (R ⧸ I)]
  [Module.Finite R N] [Module.Finite R M]

theorem comparison_acyclic (hI : I ≤ Ideal.jacobson ⊥) :
    Acyclic (Cone (Append.Term L (Two k R N M)) (Append.Term L (TwoK k R N M I)))
      (coneD (comparison k I p)) :=
  Append.cone_exact _ _ _ (commutes k I p) (linear_diff k p) (extended_diff k I p)
    (comparison_cone k R N M I hI)

theorem comparison_iso (hI : I ≤ Ideal.jacobson ⊥) (q : ℕ) :
    Function.Bijective (cohomMap (comparison k I p) q) :=
  cohom_bijective_of_cone _ (comparison_acyclic k I p hI) q

end CompleteTarget

theorem finite_comparison_iso [IsNoetherianRing R] [IsAdicComplete I R]
    [FiniteDimensional k (R ⧸ I)] [Module.Finite R N] [Module.Finite R M] [Module.Finite R L]
    (hI : I ≤ Ideal.jacobson ⊥) (q : ℕ) :
    letI := finite_complete I L hI
    Function.Bijective (cohomMap (comparison k I p) q) := by
  letI := finite_complete I L hI
  exact comparison_iso k I p hI q

#print axioms limitPairing
#print axioms extended_continuous
#print axioms commutes
#print axioms extended_diff
#print axioms ordinary_sq
#print axioms completed_sq
#print axioms finite_comparison_iso
end HigherReconstruction.PCTensor.Pairing

