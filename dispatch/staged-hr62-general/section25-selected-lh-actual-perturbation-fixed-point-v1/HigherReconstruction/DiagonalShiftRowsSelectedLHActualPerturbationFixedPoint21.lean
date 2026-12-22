import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedRows21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbationLowers21

/-! The actual selected word sum is the reverse perturbation resolvent.
The equation below is not postulated of a new model or of an arbitrary
Taylor array: it follows from the particular per-word cutoff and the
length drop of the original δH. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHProjectPerturbationStep_short21 (n : ℕ)
    (x : Words k (Letter S)) (hx : x ∈ Short k (Letter S) (n+1)) :
    selectedLHProjectPerturbationStep21 S C x ∈ Short k (Letter S) n :=
  selectedLHActualProjectStep_lowers21 S C n x hx

/-- The forward map of this isomorphism is literally 1−δH. -/
def selectedLHProjectResolvent21 : Words k (Letter S) ≃ₗ[k] Words k (Letter S) :=
  LinearEquiv.ofBijective
    (1 - selectedLHProjectPerturbationStep21 S C)
    (one_sub_bijective _ (selectedLHProjectPerturbationStep_short21 S C))

theorem selectedLHPerturbedProjection_resolvent21 :
    selectedLHPerturbedProjection21 S C =
      (selectedLHTensorProjection21 S C).comp (selectedLHProjectResolvent21 S C).symm.toLinearMap := by
  apply HHBarMap.ext_word
  intro w
  let N : Module.End k (Words k (Letter S)) := selectedLHProjectPerturbationStep21 S C
  let r := w.length+1
  have z : (N ^ r) (word w) = 0 :=
    power_kills N (selectedLHProjectPerturbationStep_short21 S C) r (word w)
      (word_short w (Nat.lt_succ_self w.length))
  have e : (1 - N) (geometric N r (word w)) = word w := by
    rw [← Module.End.mul_apply, geom_left]
    change word w - (N ^ r) (word w) = word w
    rw [z, sub_zero]
  have inv : (selectedLHProjectResolvent21 S C).symm (word w) =
      geometric N r (word w) := by
    apply (selectedLHProjectResolvent21 S C).injective
    rw [LinearEquiv.apply_symm_apply]
    change word w = (1 - N) (geometric N r (word w))
    exact e.symm
  rw [selectedLHPerturbedProjection_word21, LinearMap.comp_apply]
  change selectedLHTensorProjection21 S C (geometric N r (word w)) =
    selectedLHTensorProjection21 S C ((selectedLHProjectResolvent21 S C).symm (word w))
  rw [inv]

theorem selectedLHPerturbedProjection_fixedPoint21 :
    selectedLHPerturbedProjection21 S C =
      selectedLHTensorProjection21 S C +
        (selectedLHPerturbedProjection21 S C).comp (selectedLHProjectPerturbationStep21 S C) := by
  apply LinearMap.ext
  intro x
  let N : Module.End k (Words k (Letter S)) := selectedLHProjectPerturbationStep21 S C
  have h : selectedLHPerturbedProjection21 S C ((1 - N) x) =
      selectedLHTensorProjection21 S C x := by
    rw [selectedLHPerturbedProjection_resolvent21, LinearMap.comp_apply]
    change selectedLHTensorProjection21 S C
      ((selectedLHProjectResolvent21 S C).symm ((selectedLHProjectResolvent21 S C) x)) =
        selectedLHTensorProjection21 S C x
    rw [LinearEquiv.symm_apply_apply]
  change selectedLHPerturbedProjection21 S C (x - N x) = _ at h
  rw [map_sub] at h
  change selectedLHPerturbedProjection21 S C x =
    selectedLHTensorProjection21 S C x + selectedLHPerturbedProjection21 S C (N x)
  rw [← h, sub_add_cancel]

/-- Compare the two actual defects after precomposition, not before
establishing local nilpotence. Used both for the coalgebra defect and for
the chain defect of the same perturbed projection. -/
theorem selectedLHProjectPerturbation_eq_zero21
    {M : Type} [AddCommGroup M] [Module k M] (L : Words k (Letter S) →ₗ[k] M)
    (h : L = L.comp (selectedLHProjectPerturbationStep21 S C)) : L = 0 := by
  apply LinearMap.ext
  intro x
  let N : Module.End k (Words k (Letter S)) := selectedLHProjectPerturbationStep21 S C
  obtain ⟨y,hy⟩ := (one_sub_bijective N (selectedLHProjectPerturbationStep_short21 S C)).2 x
  have e := LinearMap.congr_fun h y
  change L y = L (N y) at e
  rw [← hy]
  change L (y - N y) = 0
  rw [map_sub, e, sub_self]

#print axioms selectedLHPerturbedProjection_resolvent21
#print axioms selectedLHPerturbedProjection_fixedPoint21
#print axioms selectedLHProjectPerturbation_eq_zero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
