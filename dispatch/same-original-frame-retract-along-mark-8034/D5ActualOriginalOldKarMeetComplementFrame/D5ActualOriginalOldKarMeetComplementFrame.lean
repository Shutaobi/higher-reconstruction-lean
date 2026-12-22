import D5ActualMeetFiniteStructureRetract
import D5ActualMeetCoefficientModuleMapAdditiveLaws
import D5ActualOriginalOldKarComplementDecomposition

/-! Adjoin the literal O coordinate to a real local complement frame,
and transport it to the same old U by a supplied marked sheaf iso.
The output is the actual categorical retract consumed by 7707/7717. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open scoped BigOperators

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {P U C : (independentOldRawScheme K).Modules}
variable (W : (independentOldRawScheme K).Opens)
local notation "O₀" => nativeStructureModule (independentOldRawScheme K)

def nativeD5OriginalOldKarMeetRetractOfDecomposition {n : ℕ}
    (e : U ≅ (O₀ ⨯ C)) (F : NativeActualMeetFiniteStructureRetract C W (Fin n)) :
    NativeActualMeetFiniteStructureRetract U W (Fin (n + 1)) := by
  let a := nativeActualMeetCoefficientModuleMap W (nativeD5OriginalOldKarDecompositionProjection K e)
  let b := nativeActualMeetCoefficientModuleMap W (nativeD5OriginalOldKarDecompositionUnit K e)
  let l := nativeActualMeetCoefficientModuleMap W (nativeD5OriginalOldKarComplementProjection K e)
  let k := nativeActualMeetCoefficientModuleMap W (nativeD5OriginalOldKarComplementInclusion K e)
  have hBlocks : (a ≫ b) + (l ≫ k) = 𝟙 (nativeActualMeetCoefficientSheaf W U) := by
    calc
      _ = nativeActualMeetCoefficientModuleMap W
          ((nativeD5OriginalOldKarDecompositionProjection K e ≫
            nativeD5OriginalOldKarDecompositionUnit K e) +
          (nativeD5OriginalOldKarComplementProjection K e ≫
            nativeD5OriginalOldKarComplementInclusion K e)) := by
        simp only [nativeActualMeetCoefficientModuleMap_add, nativeActualMeetCoefficientModuleMap_comp, a, b, l, k]
      _ = _ := by
        rw [nativeD5OriginalOldKarDecomposition_twoBlocks, nativeActualMeetCoefficientModuleMap_id]
  have hTail : (∑ i : Fin n, (l ≫ F.inclusion i) ≫ (F.projection i ≫ k)) = l ≫ k := by
    calc
      _ = ∑ i : Fin n, l ≫ (F.inclusion i ≫ F.projection i) ≫ k := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Category.assoc]
      _ = l ≫ (∑ i : Fin n, F.inclusion i ≫ F.projection i) ≫ k := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = _ := by rw [F.split, Category.id_comp]
  refine ⟨Fin.cases a (fun i => l ≫ F.inclusion i),
    Fin.cases b (fun i => F.projection i ≫ k), ?_⟩
  rw [Fin.sum_univ_succ]
  change (a ≫ b) + (∑ i : Fin n, (l ≫ F.inclusion i) ≫ (F.projection i ≫ k)) =
    𝟙 (nativeActualMeetCoefficientSheaf W U)
  rw [hTail]
  exact hBlocks

def nativeD5OriginalOldKarMeetRetractTransport {n : ℕ}
    (e : P ≅ (O₀ ⨯ C)) (b : P ≅ U) (F : NativeActualMeetFiniteStructureRetract C W (Fin n)) :
    NativeActualMeetFiniteStructureRetract U W (Fin (n + 1)) :=
  nativeD5OriginalOldKarMeetRetractOfDecomposition K W (b.symm.trans e) F

theorem nativeD5OriginalOldKarMeetRetractTransport_reads_mark {n : ℕ}
    (e : P ≅ (O₀ ⨯ C)) (b : P ≅ U) (F : NativeActualMeetFiniteStructureRetract C W (Fin n))
    (j : O₀ ⟶ U) (p : U ⟶ O₀)
    (hj : nativeD5OriginalOldKarDecompositionUnit K e ≫ b.hom = j)
    (hp : b.hom ≫ p = nativeD5OriginalOldKarDecompositionProjection K e) :
    let R := nativeD5OriginalOldKarMeetRetractTransport K W e b F
    R.inclusion 0 = nativeActualMeetCoefficientModuleMap W p ∧
      R.projection 0 = nativeActualMeetCoefficientModuleMap W j := by
  obtain ⟨ej, ep⟩ := nativeD5OriginalOldKarDecomposition_transport_reads K e b j p hj hp
  exact ⟨congrArg (nativeActualMeetCoefficientModuleMap W) ep,
    congrArg (nativeActualMeetCoefficientModuleMap W) ej⟩

#print axioms nativeD5OriginalOldKarMeetRetractTransport
#print axioms nativeD5OriginalOldKarMeetRetractTransport_reads_mark
end HigherReconstruction.D5ActualAffine
end
