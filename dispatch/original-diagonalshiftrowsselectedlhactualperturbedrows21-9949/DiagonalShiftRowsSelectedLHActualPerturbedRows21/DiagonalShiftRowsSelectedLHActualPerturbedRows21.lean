import HigherReconstruction.DiagonalShiftRowsNativeUnitSDRUnary21
import HigherReconstruction.DiagonalShiftRowsNativeSelectedLHBarHomotopy21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryPerturbation21

/-! Actual reverse perturbation on the two selected objects and their
original shifts. The coefficient in length r is a finite sum in the
original tensor word space; the target letters are exactly S.labels.Label.
This file gives the coefficients and the arity-one data, not the
higher morphism, square, or strict-unit laws of ObjectLH. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

/-- Read the fixed cohomology basis, in the same opposite storage order
as S.place, through the original chosen closed section. -/
def selectedLHCohomologyInclusionUnary21 :
    Letters k S.labels.Label →ₗ[k] Letters k (Letter S) :=
  unary (fun
    | [a] => encode S a.1.2 a.1.1 a.2.1
        (C.inc a.1.2 a.1.1 a.2.1 (S.basis a.1.2 a.1.1 a.2.1 a.2.2))
    | _ => 0)

def selectedLHTensorProjection21 :
    Words k (Letter S) →ₗ[k] Words k S.labels.Label :=
  (BarTriangular.diagonal (selectedUnitSDRUnary21 S C)).toLinearMap

def selectedLHTensorInclusion21 :
    Words k S.labels.Label →ₗ[k] Words k (Letter S) :=
  (BarTriangular.diagonal (selectedLHCohomologyInclusionUnary21 S C)).toLinearMap

theorem selectedLHTensorProjection_inclusion21 :
    (selectedLHTensorProjection21 S C).comp (selectedLHTensorInclusion21 S C) =
      LinearMap.id := by
  have e : (selectedUnitSDRUnary21 S C).comp (selectedLHCohomologyInclusionUnary21 S C) =
      LinearMap.id := by
    apply HHBarMap.ext_letter
    intro a
    rcases a with ⟨⟨j,i⟩,n,a⟩
    rw [LinearMap.comp_apply, selectedLHCohomologyInclusionUnary21, unary_single]
    change selectedUnitSDRUnary21 S C (encode S i j n (C.inc i j n (S.basis i j n a))) =
      Finsupp.single (S.place i j n a) 1
    rw [selectedUnitSDRUnary_at21, C.pi, ShiftRows.row,
      Module.Basis.repr_self, Finsupp.embDomain_single]
  apply LinearMap.ext
  intro x
  change ((BarTriangular.diagonal (selectedUnitSDRUnary21 S C)).comp
    (BarTriangular.diagonal (selectedLHCohomologyInclusionUnary21 S C))) x = x
  rw [diagonal_comp, e, diagonal_id]
  rfl

/-- The positively signed perturbation step is δH. The inherited
suspension convention has B₁H+HB₁=IP−1, not 1−IP. -/
def selectedLHProjectPerturbationStep21 : Module.End k (Words k (Letter S)) :=
  (selectedLHBinaryPerturbation21 S).comp (selectedLHBarHomotopy21 S C)

/-- Extend the actual finite word sum linearly, not by a choice of a cutoff
on each representative of a cohomology class. -/
def selectedLHPerturbedProjection21 :
    Words k (Letter S) →ₗ[k] Words k S.labels.Label :=
  Finsupp.linearCombination k fun u =>
    selectedLHTensorProjection21 S C
      (geometric (selectedLHProjectPerturbationStep21 S C)
        ((FreeMonoid.toList u).length + 1) (word (FreeMonoid.toList u)))

theorem selectedLHPerturbedProjection_word21 (w : List (Letter S)) :
    selectedLHPerturbedProjection21 S C (word w) =
      selectedLHTensorProjection21 S C
        (geometric (selectedLHProjectPerturbationStep21 S C) (w.length + 1) (word w)) := by
  let v : FreeMonoid (Letter S) → Words k S.labels.Label := fun u =>
    selectedLHTensorProjection21 S C
      (geometric (selectedLHProjectPerturbationStep21 S C)
        ((FreeMonoid.toList u).length + 1) (word (FreeMonoid.toList u)))
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) 1) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=v) k 1 _).trans (one_smul _ _)

private theorem selectedLHBinaryPerturbation_letter21 (x : Letters k (Letter S)) :
    selectedLHBinaryPerturbation21 S (letter x) = 0 := by
  have e : (selectedLHBinaryPerturbation21 S).comp letter = 0 := by
    apply HHBarMap.ext_letter
    intro a
    rw [LinearMap.comp_apply, letter_single, one_smul,
      selectedLHBinaryPerturbation_single21, LinearMap.zero_apply]
  exact LinearMap.congr_fun e x

private theorem selectedLHBarHomotopy_singleVector21 (a : Letter S) :
    selectedLHBarHomotopy21 S C (word [a]) = letter (selectedLHHomotopyRows21 S C [a]) := by
  have e : expand (selectedLHProjectorRows21 S C) (1 : Words k (Letter S)) = 1 := by
    simpa only [word_nil] using expand_empty (selectedLHProjectorRows21 S C)
  rw [selectedLHBarHomotopy21, marked_word]
  simp [insertionSites, splits, markAt, word_nil, parity_one, e]

private theorem selectedLHPerturbedProjection_singleWord21 (a : Letter S) :
    selectedLHPerturbedProjection21 S C (word [a]) =
      selectedLHTensorProjection21 S C (word [a]) := by
  have z : selectedLHProjectPerturbationStep21 S C (word [a]) = 0 := by
    rw [selectedLHProjectPerturbationStep21, LinearMap.comp_apply,
      selectedLHBarHomotopy_singleVector21, selectedLHBinaryPerturbation_letter21]
  rw [selectedLHPerturbedProjection_word21]
  change selectedLHTensorProjection21 S C
    (geometric (selectedLHProjectPerturbationStep21 S C) 2 (word [a])) = _
  have g₂ : geometric (selectedLHProjectPerturbationStep21 S C) 2 =
      1 + selectedLHProjectPerturbationStep21 S C := by simp [geometric]
  rw [g₂]
  change selectedLHTensorProjection21 S C
    (word [a] + selectedLHProjectPerturbationStep21 S C (word [a])) = _
  rw [z, add_zero]

/-- Actual candidate for the suspended transferred differential. -/
def selectedLHTransferredBarD21 :
    Words k S.labels.Label →ₗ[k] Words k S.labels.Label :=
  (selectedLHPerturbedProjection21 S C).comp
    ((selectedLHBinaryPerturbation21 S).comp (selectedLHTensorInclusion21 S C))

/-- These are the two coefficients to decode into the exact Feed types of
ObjectLH; the minus converts its signed insertion back to operation. -/
def selectedLHProjectionTaylor21 (w : List (Letter S)) : Letters k S.labels.Label :=
  corestrict (selectedLHPerturbedProjection21 S C (word w))

def selectedLHOperationTaylor21 (w : List S.labels.Label) : Letters k S.labels.Label :=
  -corestrict (selectedLHTransferredBarD21 S C (word w))

theorem selectedLHProjectionTaylor_single21 (i j : Slot.{0}) (n : ℤ)
    (a : IX S i j n) :
    selectedLHProjectionTaylor21 S C [pos S i j n a] =
      S.row i j n (C.proj i j n (B S i j n a)) := by
  rw [selectedLHProjectionTaylor21, selectedLHPerturbedProjection_singleWord21,
    selectedLHTensorProjection21]
  have e := LinearMap.congr_fun (corestrict_diagonal (selectedUnitSDRUnary21 S C))
    (word [pos S i j n a])
  rw [LinearMap.comp_apply, LinearMap.comp_apply, corestrict_word] at e
  change corestrict ((BarTriangular.diagonal (selectedUnitSDRUnary21 S C)).toLinearMap
      (word [pos S i j n a])) =
    selectedUnitSDRUnary21 S C (Finsupp.single (pos S i j n a) 1) at e
  rw [← encode_atom, selectedUnitSDRUnary_at21] at e
  exact e

theorem selectedLHOperationTaylor_single21 (a : S.labels.Label) :
    selectedLHOperationTaylor21 S C [a] = 0 := by
  have i₁ : selectedLHTensorInclusion21 S C (word [a]) =
      letter (selectedLHCohomologyInclusionUnary21 S C (Finsupp.single a 1)) := by
    change BarTriangular.diagonal (selectedLHCohomologyInclusionUnary21 S C) (word [a]) = _
    rw [diagonal_word]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [selectedLHOperationTaylor21, selectedLHTransferredBarD21,
    LinearMap.comp_apply, LinearMap.comp_apply, i₁, selectedLHBinaryPerturbation_letter21,
    map_zero, map_zero, neg_zero]

#print axioms selectedLHTensorProjection_inclusion21
#print axioms selectedLHPerturbedProjection_word21
#print axioms selectedLHProjectionTaylor_single21
#print axioms selectedLHOperationTaylor_single21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
