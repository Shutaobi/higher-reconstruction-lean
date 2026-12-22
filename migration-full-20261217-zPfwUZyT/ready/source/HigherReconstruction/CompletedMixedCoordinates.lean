import HigherReconstruction.DiagonalDualCoordinates
import HigherReconstruction.PairedFiniteReduction
import HigherReconstruction.SpecializedDiagonalWeights

/-!
# The literal mixed coordinate functionals, before and after specialization

Dual coordinates are values on actual basis vectors. The source weight
splits as aDot on creation coordinates and the certified corrected
weights on dual coordinates. The target is the actual u(F,Fᵢ) row.
-/

namespace HigherReconstruction.CompletedMixedCoordinates

open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization ExteriorCoordinates KoszulHessian KoszulFiniteExtension
open PairedFiniteReduction SpecializedDiagonalWeights FormalDiagonalHessian

noncomputable section



variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

abbrev Index (I : Type*) [Fintype I] := Fin (Fintype.card (Option I))
abbrev SourceVectors (k I : Type*) [CommRing k] := CompletedDiagonalFormal.V k I
abbrev TargetVectors (k I : Type*) [CommRing k] := Option I → Target k I

def enumeration (I : Type*) [Fintype I] : Option I ≃ Index I := Fintype.equivFin _

def correctedRow (F : P k I) : SourceVectors k I :=
  fun i ↦ symbolWeight F (0, LinearMap.proj i)

def finiteRow (F : P k I) : Index I → S k I :=
  fun j ↦ correctedRow F ((enumeration I).symm j)

def srcCoords : (Index I → S k I) ≃ₗ[S k I] SourceVectors k I :=
  piCongr (S k I) (enumeration I).symm

def srcEquiv : (SourceVectors k I × (Index I → S k I)) ≃ₗ[S k I]
    Pair (S k I) (SourceVectors k I) :=
  (LinearEquiv.refl (S k I) (SourceVectors k I)).prodCongr
    (srcCoords.trans (dualCoordinates (R := S k I) (I := I)).symm)

def tgtEquiv : (Index I → Target k I) ≃ₗ[Target k I] TargetVectors k I :=
  piCongr (Target k I) (enumeration I).symm

omit [CharZero k] in
theorem symbolWeight_pair (F : P k I) (x z : SourceVectors k I) :
    symbolWeight F (x, row z) = aDot x + row (correctedRow F) z := by
  have h := pair_functional_apply (R := S k I) (I := I) (symbolWeight F) x z
  have hx : symbolWeight F (x, 0) = aDot x := by
    simp only [symbolWeight, weight_apply, shifted_apply, map_zero, smul_zero,
      sub_zero, LinearMap.zero_apply, add_zero]
  rw [hx] at h
  exact h

omit [CharZero k] in
theorem source_equiv_weight (F : P k I) :
    (symbolWeight F).comp (srcEquiv (k := k) (I := I)).toLinearMap =
      sideWeight aDot (finiteRow F) := by
  apply LinearMap.ext
  rintro ⟨x, z⟩
  change symbolWeight F (x, row (srcCoords z)) = _
  rw [symbolWeight_pair, sideWeight_apply]
  congr 1
  rw [row_apply, dot_apply]
  refine Fintype.sum_equiv (enumeration I) _ _ (fun i ↦ ?_)
  simp [finiteRow, srcCoords, piCongr]

theorem target_equiv_weight (F : P k I) :
    (row (diagonalWeight F)).comp (tgtEquiv (k := k) (I := I)).toLinearMap =
      dot (fun j ↦ specialize (finiteRow F j)) := by
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply, row_apply, dot_apply]
  refine Fintype.sum_equiv (enumeration I) _ _ (fun i ↦ ?_)
  simp [finiteRow, correctedRow, tgtEquiv, piCongr, specializes_corrected_weight]

#print axioms symbolWeight_pair
#print axioms source_equiv_weight
#print axioms target_equiv_weight

end

end HigherReconstruction.CompletedMixedCoordinates

