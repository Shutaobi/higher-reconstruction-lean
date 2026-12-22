import D5ActualOriginalEndCechStacksTupleDifferential
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! Higher positive cohomology of the actual same End(T₀) follows
from the literal signed increasing-tuple primitive in degree n+2.
The premise is the output of the named higher direct image and
Čech comparisons; this does not supply those named comparisons. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U
local notation "E₀" => nativeActualMeetEndModuleSheaf T₀

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

theorem nativeD5OriginalOldSameUEnd_higherCoh_of_tuplePrimitive (n : ℕ)
    (primitive : ∀ z : NativeD5OriginalEndCechOrderedSlots K T₀ (n + 2),
      nativeD5OriginalEndCechOrderedDifferential K T₀ (n + 2) z = 0 →
        ∃ b : NativeD5OriginalEndCechOrderedSlots K T₀ (n + 1),
          nativeD5OriginalEndCechOrderedDifferential K T₀ (n + 1) b = z) :
    Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T₀ (n + 1)) := by
  let e₀ := nativeD5OriginalEndCechOrderedAddEquiv K T₀ (n + 1)
  let e₁ := nativeD5OriginalEndCechOrderedAddEquiv K T₀ (n + 2)
  let e₂ := nativeD5OriginalEndCechOrderedAddEquiv K T₀ (n + 3)
  have exactHigher : Function.Exact (nativeD5OriginalEndSheafTopDifferential K T₀ (n + 1))
      (nativeD5OriginalEndSheafTopDifferential K T₀ (n + 2)) := by
    intro x
    constructor
    · intro hx
      have hc : nativeD5OriginalEndCechOrderedDifferential K T₀ (n + 2) (e₁ x) = 0 := by
        calc
          _ = e₂ (nativeD5OriginalEndSheafTopDifferential K T₀ (n + 2) x) :=
            (nativeD5OriginalEndCechOrderedDifferential_compare K T₀ (n + 2) x).symm
          _ = e₂ 0 := congrArg e₂ hx
          _ = 0 := map_zero e₂
      obtain ⟨b,hb⟩ := primitive (e₁ x) hc
      refine ⟨e₀.symm b, e₁.injective ?_⟩
      calc
        _ = nativeD5OriginalEndCechOrderedDifferential K T₀ (n + 1) (e₀ (e₀.symm b)) :=
          nativeD5OriginalEndCechOrderedDifferential_compare K T₀ (n + 1) (e₀.symm b)
        _ = nativeD5OriginalEndCechOrderedDifferential K T₀ (n + 1) b :=
          congrArg (nativeD5OriginalEndCechOrderedDifferential K T₀ (n + 1))
            (e₀.apply_symm_apply b)
        _ = e₁ x := hb
    · rintro ⟨y,rfl⟩
      exact DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_square K E₀ ⊤ (n + 1)) y
  exact vanishes exactHigher

#print axioms nativeD5OriginalOldSameUEnd_higherCoh_of_tuplePrimitive
end HigherReconstruction.D5ActualAffine
end
