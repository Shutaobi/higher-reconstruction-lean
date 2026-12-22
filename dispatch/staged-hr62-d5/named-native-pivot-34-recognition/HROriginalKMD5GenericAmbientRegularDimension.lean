import HROriginalKMD5GenericAmbientPrimeChain
import HROriginalKMD5GenericAmbientParameters
import HROriginalKMRegularLocalTransport
import Mathlib.Data.Fin.VecNotation

/-! The ambient stalk at the original generic singular section has
dimension three and its actual X, Y-a, Z-b generate its maximal ideal
minimally. The correct standard input is regularity of the entire
original four-variable formal disk, not a new assumption on this stalk. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

def D5FormalAmbientRegular_032C_0AFS : Prop :=
  ∀ (K : Type u) [Field K], RegularRing (S K)

variable {K : Type u} [Field K] (c : K)

private def originalD5GenericThreeChartIndex : Fin 3 → Chart.Axis :=
  ![Chart.Axis.x, Chart.Axis.u, Chart.Axis.z]

private theorem originalD5GenericThreeChartIndex_surj :
    Function.Surjective originalD5GenericThreeChartIndex := by
  intro j
  cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem originalD5GenericAmbientParameters_fin_range :
    Set.range (fun j : Fin 3 => originalD5AmbientGenericParameters c
      (originalD5GenericThreeChartIndex j)) =
      Set.range (originalD5AmbientGenericParameters c) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨originalD5GenericThreeChartIndex j, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := originalD5GenericThreeChartIndex_surj j
    exact ⟨i, rfl⟩

theorem originalD5AmbientGenericLocal_regular_dimension (disk : D5FormalAmbientRegular_032C_0AFS.{u}) :
    IsNoetherianRing (OriginalD5AmbientGenericLocal c) ∧
      KrullDimensionExactly (OriginalD5AmbientGenericLocal c) 3 ∧
        MinimalGeneratorCount (IsLocalRing.maximalIdeal (OriginalD5AmbientGenericLocal c)) 3 := by
  let P := RingHom.ker (originalD5AmbientAxisRead c)
  letI : P.IsPrime := RingHom.ker_isPrime (originalD5AmbientAxisRead c)
  have h : RegularLocalAt P := (disk K).2 P ‹P.IsPrime›
  obtain ⟨hN, n, hdim, hgen⟩ := regularLocalRingByDimension_atPrime P h
  have hl : 3 ≤ n := hdim.2 3 (originalD5AmbientGenericPrimeChain_three c)
  have hfin : Ideal.span (Set.range (fun j : Fin 3 =>
      originalD5AmbientGenericParameters c (originalD5GenericThreeChartIndex j))) =
      IsLocalRing.maximalIdeal (OriginalD5AmbientGenericLocal c) := by
    rw [originalD5GenericAmbientParameters_fin_range, originalD5AmbientGenericParameters_span_maximal]
  have hu : n ≤ 3 := hgen.2 3
    (fun j => originalD5AmbientGenericParameters c (originalD5GenericThreeChartIndex j)) hfin
  have hn : n = 3 := Nat.le_antisymm hu hl
  subst n
  exact ⟨hN, hdim, hgen⟩

#print axioms originalD5AmbientGenericLocal_regular_dimension
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
