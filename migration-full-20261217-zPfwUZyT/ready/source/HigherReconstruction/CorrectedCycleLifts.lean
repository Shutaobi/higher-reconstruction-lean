import HigherReconstruction.CorrectedWeightSection
import HigherReconstruction.SemilinearExterior
import HigherReconstruction.CompletedMixedReduction

/-!
# Actual corrected-only cycle lifts along the literal coefficient section

The section lifts coefficients and goes only into the corrected vector
summand. On exterior symbols its left inverse erases the creation
directions and specializes the coefficients. Both are literal chain maps.
-/

namespace HigherReconstruction.CorrectedCycleLifts

open CompletedDiagonalOperators CompletedDiagonalFormal CompletedDiagonalCliffordMap
open CompletedDiagonalSpecialization CompletedMixedCoordinates CompletedMixedReduction
open CorrectedWeightSection FormalDiagonalHessian KoszulHessian SpecializedDiagonalWeights

noncomputable section

section Coordinates
variable {R T J : Type*} [CommRing R] [CommRing T]

def coeffVector (f : R →+* T) : (J → R) →ₛₗ[f] (J → T) where
  toFun x i := f (x i)
  map_add' x y := funext fun i ↦ map_add f (x i) (y i)
  map_smul' r x := funext fun i ↦ map_mul f r (x i)

end Coordinates

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

abbrev MixedVectors (k I : Type*) [CommRing k] := Pair (S k I) (SourceVectors k I)

def cVectorLift :
    TargetVectors k I →ₛₗ[sectionMap (k := k) (I := I)] MixedVectors k I :=
  (LinearMap.inr (S k I) (SourceVectors k I) (D k I)).comp
    ((dualCoordinates (R := S k I) (I := I)).symm.toLinearMap.comp (coeffVector sectionMap))

def cVectorProject :
    MixedVectors k I →ₛₗ[specialize (k := k) (I := I)] TargetVectors k I :=
  (coeffVector specialize).comp ((dualCoordinates (R := S k I) (I := I)).toLinearMap.comp
    (LinearMap.snd (S k I) (SourceVectors k I) (D k I)))

omit [CharZero k] in
theorem cVectorLift_apply (z : TargetVectors k I) :
    cVectorLift z = (0, row (fun i ↦ sectionMap (z i))) := rfl

omit [CharZero k] in
theorem cVectorProject_apply (x : MixedVectors k I) (i : Option I) :
    cVectorProject x i = specialize (x.2 (Pi.single i 1)) := rfl

omit [CharZero k] in
theorem cVector_left_inv (z : TargetVectors k I) : cVectorProject (cVectorLift z) = z := by
  funext i
  rw [cVectorProject_apply, cVectorLift_apply, row_basis, specialize_section]

theorem cVectorLift_weight (F : P k I) (z : TargetVectors k I) :
    symbolWeight F (cVectorLift z) = sectionMap (row (diagonalWeight F) z) := by
  rw [cVectorLift_apply, symbolWeight_pair, map_zero, zero_add, row_apply, row_apply, map_sum]
  simp only [correctedRow_exact, map_mul]

omit [CharZero k] [DecidableEq I] in
theorem aDot_specializes_zero (x : SourceVectors k I) : specialize (aDot x) = 0 := by
  rw [aDot, row_apply, map_sum]
  simp [map_mul]

theorem cVectorProject_weight (F : P k I) (x : MixedVectors k I) :
    row (diagonalWeight F) (cVectorProject x) = specialize (symbolWeight F x) := by
  obtain ⟨v, f⟩ := x
  let z := dualCoordinates (R := S k I) (I := I) f
  have hf : row z = f := (dualCoordinates (R := S k I) (I := I)).symm_apply_apply f
  rw [← hf, symbolWeight_pair, map_add, aDot_specializes_zero, zero_add, row_apply,
    row_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cVectorProject_apply, row_basis, map_mul, correctedRow_exact, specialize_section]

def cLiftExterior :
    Ext (Target k I) (TargetVectors k I) →+* Ext (S k I) (MixedVectors k I) :=
  SemilinearExterior.map sectionMap cVectorLift

def cProjectExterior :
    Ext (S k I) (MixedVectors k I) →+* Ext (Target k I) (TargetVectors k I) :=
  SemilinearExterior.map specialize cVectorProject

omit [CharZero k] in
theorem exterior_left_inv (x : Ext (Target k I) (TargetVectors k I)) :
    cProjectExterior (cLiftExterior x) = x :=
  SemilinearExterior.map_left_inv sectionMap specialize cVectorLift cVectorProject
    specialize_section cVector_left_inv x

theorem cLiftExterior_chain (F : P k I) (x : Ext (Target k I) (TargetVectors k I)) :
    contract (symbolWeight F) (cLiftExterior x) =
      cLiftExterior (contract (row (diagonalWeight F)) x) :=
  SemilinearExterior.map_contract sectionMap cVectorLift _ _ (cVectorLift_weight F) x

theorem cProjectExterior_chain (F : P k I) (x : Ext (S k I) (MixedVectors k I)) :
    contract (row (diagonalWeight F)) (cProjectExterior x) =
      cProjectExterior (contract (symbolWeight F) x) :=
  SemilinearExterior.map_contract specialize cVectorProject _ _ (cVectorProject_weight F) x

def liftEnd (F : P k I) (x : Ext (Target k I) (TargetVectors k I)) :
    Ops (S k I) (SourceVectors k I) :=
  (diagonalSymbol F).symm (cLiftExterior x)

/-- The literal exterior-symbol projection, not an algebra
homomorphism out of End(Δ). -/
def projectEnd (F : P k I) (x : Ops (S k I) (SourceVectors k I)) :
    Ext (Target k I) (TargetVectors k I) :=
  cProjectExterior (diagonalSymbol F x)

theorem liftEnd_chain (F : P k I) (x : Ext (Target k I) (TargetVectors k I)) :
    delta (DDelta (embedPotential F)) (liftEnd F x) =
      liftEnd F (contract (row (diagonalWeight F)) x) := by
  apply (diagonalSymbol F).injective
  change diagonalSymbol F (delta (DDelta (embedPotential F))
    ((diagonalSymbol F).symm (cLiftExterior x))) =
    diagonalSymbol F ((diagonalSymbol F).symm (cLiftExterior (contract (row (diagonalWeight F)) x)))
  rw [diagonalSymbol_chain, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    cLiftExterior_chain]

theorem projectEnd_chain (F : P k I) (x : Ops (S k I) (SourceVectors k I)) :
    contract (row (diagonalWeight F)) (projectEnd F x) =
      projectEnd F (delta (DDelta (embedPotential F)) x) := by
  simp only [projectEnd, diagonalSymbol_chain, cProjectExterior_chain]

omit [CharZero k] in
theorem project_liftEnd (F : P k I) (x : Ext (Target k I) (TargetVectors k I)) :
    projectEnd F (liftEnd F x) = x := by
  simp only [projectEnd, liftEnd, LinearEquiv.apply_symm_apply, exterior_left_inv]

theorem corrected_cycle_lift (F : P k I) (x : Ext (Target k I) (TargetVectors k I))
    (hx : contract (row (diagonalWeight F)) x = 0) :
    delta (DDelta (embedPotential F)) (liftEnd F x) = 0 ∧ projectEnd F (liftEnd F x) = x := by
  refine ⟨?_, project_liftEnd F x⟩
  rw [liftEnd_chain, hx]
  change (diagonalSymbol F).symm (cLiftExterior (k := k) (I := I) 0) = 0
  rw [(cLiftExterior (k := k) (I := I)).map_zero]
  exact ((diagonalSymbol F).symm.toLinearMap).map_zero

#print axioms cVectorLift_weight
#print axioms cVectorProject_weight
#print axioms exterior_left_inv
#print axioms liftEnd_chain
#print axioms projectEnd_chain
#print axioms corrected_cycle_lift

end

end HigherReconstruction.CorrectedCycleLifts

