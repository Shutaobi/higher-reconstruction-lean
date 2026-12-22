import D5ActualOriginalOldSameUFunctionalTransportRead
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualOriginalFirstOrderedAtlas
import HROriginalKMCompletedAffineOverIndependentOld

/-! The old open built by the actual same-U functional transport
has the same points as the corresponding original independent
old affine anchor. The chart label is the literal Fin6 index,
where zero is the sixth chart. No bundle is chosen again. -/
open AlgebraicGeometry CategoryTheory
noncomputable section

namespace HigherReconstruction.D5ActualAffine

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMCompletedAffineOverIndependentOld

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUOldWindow_oneIso (W : (literalSixChartScheme K).Opens) :
    nativeD5OriginalOldSameUOldWindow K W = (nativeToIndependentOldRawIso K).inv ⁻¹ᵁ W := by
  let e := nativeToIndependentOldRawIso K
  calc
    _ = (Iso.refl (independentOldRawScheme K)).inv ⁻¹ᵁ (e.inv ⁻¹ᵁ W) :=
      congrArg (fun f : independentOldRawScheme K ≅ independentOldRawScheme K =>
        f.inv ⁻¹ᵁ (e.inv ⁻¹ᵁ W)) (nativeD5IndependentOldActualGraph_independentIso_refl K)
    _ = _ := rfl

theorem nativeD5OriginalOldSameUOldWindow_anchor_range (a : Fin 6) (y : independentOldRawScheme K) :
    y ∈ nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalSixOrderedAtlas K a) ↔
      y ∈ Set.range (originalSixChartIntoIndependentOld K (nativeD5SixChartIndex a)).base := by
  rw [nativeD5OriginalOldSameUOldWindow_oneIso]
  let e := nativeToIndependentOldRawIso K
  let j := originalSixChartOpen K (nativeD5SixChartIndex a)
  change e.inv.base y ∈ Set.range j.base ↔ y ∈ Set.range (j ≫ e.hom).base
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    calc
      (j ≫ e.hom).base x = e.hom.base (j.base x) := Scheme.comp_base_apply j e.hom x
      _ = e.hom.base (e.inv.base y) := congrArg (fun z => e.hom.base z) hx
      _ = (e.inv ≫ e.hom).base y := (Scheme.comp_base_apply e.inv e.hom y).symm
      _ = y := congrArg (fun f : independentOldRawScheme K ⟶ independentOldRawScheme K =>
        f.base y) e.inv_hom_id
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    calc
      j.base x = (e.hom ≫ e.inv).base (j.base x) :=
        congrArg (fun f : literalSixChartScheme K ⟶ literalSixChartScheme K =>
          f.base (j.base x)) e.hom_inv_id.symm
      _ = e.inv.base (e.hom.base (j.base x)) := Scheme.comp_base_apply e.hom e.inv (j.base x)
      _ = e.inv.base ((j ≫ e.hom).base x) :=
        congrArg (fun z => e.inv.base z) (Scheme.comp_base_apply j e.hom x).symm
      _ = e.inv.base y := congrArg (fun z => e.inv.base z) hx

#print axioms nativeD5OriginalOldSameUOldWindow_oneIso
#print axioms nativeD5OriginalOldSameUOldWindow_anchor_range

end HigherReconstruction.D5ActualAffine
end
