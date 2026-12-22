import HigherReconstruction.PeifferIdempotent
import HigherReconstruction.PeifferStableMap
import Mathlib.LinearAlgebra.BilinearMap

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalReinsertPC
open FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
universe u

section Bare
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

private def rawCol (v : M) : Module.End R (R × M) where
  toFun z := (0, z.1 • v)
  map_add' z z' := by
    apply Prod.ext
    · exact (zero_add (0 : R)).symm
    · exact add_smul z.1 z'.1 v
  map_smul' c z := by
    apply Prod.ext
    · exact (smul_zero c : c • (0 : R) = 0).symm
    · exact mul_smul c z.1 v

def colBlock : M →ₗ[R] Module.End R (R × M) where
  toFun := rawCol R M
  map_add' u v := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact (zero_add (0 : R)).symm
    · exact smul_add z.1 u v
  map_smul' c v := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact (smul_zero c : c • (0 : R) = 0).symm
    · exact smul_comm z.1 c v

def rowBlock : (M →ₗ[R] R) →ₗ[R] Module.End R (R × M) where
  toFun φ := (LinearMap.inl R R M).comp (φ.comp (LinearMap.snd R R M))
  map_add' _ _ := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · exact (zero_add (0 : M)).symm
  map_smul' c _ := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · exact (smul_zero c : c • (0 : M) = 0).symm

private def rankOne (v : M) (φ : M →ₗ[R] R) : Module.End R M where
  toFun m := (φ m) • v
  map_add' m n := by rw [map_add, add_smul]
  map_smul' c m := by
    rw [map_smul]
    exact mul_smul c (φ m) v

private def rankOneForm : M →ₗ[R] (M →ₗ[R] R) →ₗ[R] Module.End R M :=
  LinearMap.mk₂ R (rankOne R M)
    (fun u v φ => LinearMap.ext (fun m => smul_add (φ m) u v))
    (fun c v φ => LinearMap.ext (fun m => smul_comm (φ m) c v))
    (fun v φ ψ => LinearMap.ext (fun m => add_smul (φ m) (ψ m) v))
    (fun c v φ => LinearMap.ext (fun m => mul_smul c (φ m) v))

def evaluation : M ⊗[R] (M →ₗ[R] R) →ₗ[R] Module.End R M :=
  TensorProduct.lift (rankOneForm R M)

theorem evaluation_pure (v : M) (φ : M →ₗ[R] R) (m : M) :
    evaluation R M (v ⊗ₜ[R] φ) m = φ m • v := by
  rw [evaluation, TensorProduct.lift.tmul]
  rfl

private def pushLinear : Module.End R M →ₗ[R] Module.End R (R × M) where
  toFun := Standard.push
  map_add' _ _ := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact (zero_add (0 : R)).symm
    · rfl
  map_smul' c _ := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact (smul_zero c : c • (0 : R) = 0).symm
    · rfl

end Bare
variable (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
abbrev wordsReturnPC : HigherReconstruction.IdempotentWords k (Module.End R (R × M)) :=
  ((Standard.C R M).data k).words

def cutCol : M →ₗ[k] (wordsReturnPC k R M).L :=
  ((colBlock R M).restrictScalars k).codRestrict (wordsReturnPC k R M).L (by
    intro v
    change (colBlock R M v) * (wordsReturnPC k R M).e = colBlock R M v
    apply LinearMap.ext
    intro z
    rfl)

def cutRow : (M →ₗ[R] R) →ₗ[k] (wordsReturnPC k R M).R :=
  ((rowBlock R M).restrictScalars k).codRestrict (wordsReturnPC k R M).R (by
    intro φ
    change (wordsReturnPC k R M).e * rowBlock R M φ = rowBlock R M φ
    apply LinearMap.ext
    intro z
    rfl)

def cutScalar (r : R) : (wordsReturnPC k R M).C := by
  refine ⟨r • (wordsReturnPC k R M).e, ?_, ?_⟩
  · apply LinearMap.ext
    intro z
    rfl
  · apply LinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · exact (smul_zero r : r • (0 : M) = 0).symm

def single : M →ₗ[k] (M →ₗ[R] R) →ₗ[k] (wordsReturnPC k R M).D :=
  (((TensorProduct.mk k (wordsReturnPC k R M).L (wordsReturnPC k R M).R).compl₁₂ (cutCol k R M) (cutRow k R M)).compr₂ (wordsReturnPC k R M).π)

theorem single_middle (r : R) (v : M) (φ : M →ₗ[R] R) :
    single k R M (r • v) φ = single k R M v (r • φ) := by
  have hx : (wordsReturnPC k R M).LC (cutCol k R M v) (cutScalar k R M r) = cutCol k R M (r • v) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · change (r * z.1) • v = z.1 • (r • v)
      rw [mul_comm r z.1, mul_smul]
  have hy : (wordsReturnPC k R M).CR (cutScalar k R M r) (cutRow k R M φ) = cutRow k R M (r • φ) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · exact (smul_zero r : r • (0 : M) = 0)
  change (wordsReturnPC k R M).π ((cutCol k R M (r • v)) ⊗ₜ[k] (cutRow k R M φ)) =
    (wordsReturnPC k R M).π ((cutCol k R M v) ⊗ₜ[k] (cutRow k R M (r • φ)))
  rw [← hx, ← hy]
  exact (wordsReturnPC k R M).balance _ _ _

def reinsert : M ⊗[R] (M →ₗ[R] R) →+ (wordsReturnPC k R M).D :=
  TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp (single k R M).toAddMonoidHom)
    (fun r v φ => single_middle k R M r v φ)

theorem reinsert_pure (v : M) (φ : M →ₗ[R] R) :
    reinsert k R M (v ⊗ₜ[R] φ) =
      (wordsReturnPC k R M).π ((cutCol k R M v) ⊗ₜ[k] (cutRow k R M φ)) := rfl

theorem bd_reinsert_pure (v : M) (φ : M →ₗ[R] R) :
    (wordsReturnPC k R M).bd (reinsert k R M (v ⊗ₜ[R] φ)) = Standard.push (evaluation R M (v ⊗ₜ[R] φ)) := by
  rw [reinsert_pure, (wordsReturnPC k R M).bd_pure]
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · rfl
  · exact (evaluation_pure R M v φ z.2).symm

theorem bd_reinsert (t : M ⊗[R] (M →ₗ[R] R)) :
    (wordsReturnPC k R M).bd (reinsert k R M t) = Standard.push (evaluation R M t) := by
  change (wordsReturnPC k R M).bd (reinsert k R M t) = pushLinear R M (evaluation R M t)
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro v φ
    exact bd_reinsert_pure k R M v φ
  · intro u v hu hv
    simp only [map_add, hu, hv]

def kernelReinsert (t : LinearMap.ker ((evaluation R M).restrictScalars k)) : LinearMap.ker (wordsReturnPC k R M).bd :=
  ⟨reinsert k R M t.val, by
    change (wordsReturnPC k R M).bd (reinsert k R M t.val) = 0
    rw [bd_reinsert, show evaluation R M t.val = 0 from t.property]
    exact (pushLinear R M).map_zero⟩

#print axioms single_middle
#print axioms bd_reinsert
#print axioms kernelReinsert
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalReinsertPC
