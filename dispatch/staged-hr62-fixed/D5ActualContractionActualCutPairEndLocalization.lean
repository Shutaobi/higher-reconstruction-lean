import D5ActualContractionOverlapEndCutLocalization
import D5ActualSectionCoverCutMaps

/-! Use the genuine original pair denominator to obtain the cut
pair's End localization on the two literal cut charts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {R A : CommRingCat.{u}} {T : X.Modules} {I : Type v}

theorem nativeActualContractionEnd_localizes_on_actual_cut_pair
    (π : X ⟶ Spec R) (e : R) (U : I → X.Opens) (p : I × I)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (same : U p.1 = j.opensRange)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b)
    (d : A) (pair : j ⁻¹ᵁ (U p.2) = PrimeSpectrum.basicOpen d)
    (D : NativeOriginalAtlasOverlapData T (U p.1 ⊓ U p.2) (U p.1 ⊓ U p.2))
    (point : NativeActualTPointwiseSplit T (U p.1)) :
    let a := nativeActualContractionGammaHom π
    let C := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e)
    let M := nativeActualCoverPair U p
    let N := nativeActualCoverPair (nativeActualCutCover C U) p
    letI : Module R (NativeActualEndOnOpen T M) := nativeActualEndOnOpenBaseModule a M T
    letI : Module R (NativeActualEndOnOpen T N) := nativeActualEndOnOpenBaseModule a N T
    IsLocalizedModule (Submonoid.powers e)
      (D.chartEndRestrictLinear a (nativeActualCutCover_pair_into C U p)) := by
  let a := nativeActualContractionGammaHom π
  let C := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e)
  let M := nativeActualCoverPair U p
  let hM : M ≤ j.opensRange := inf_le_left.trans (le_of_eq same)
  have pre : j ⁻¹ᵁ M = PrimeSpectrum.basicOpen d := by
    change j ⁻¹ᵁ (U p.1) ⊓ j ⁻¹ᵁ (U p.2) = _
    rw [same, j.preimage_opensRange, top_inf_eq, pair]
  let Loc (Q : X.Opens) := ∀ hQ : Q ≤ M,
    letI : Module R (NativeActualEndOnOpen T M) := nativeActualEndOnOpenBaseModule a M T
    letI : Module R (NativeActualEndOnOpen T Q) := nativeActualEndOnOpenBaseModule a Q T
    IsLocalizedModule (Submonoid.powers e) (D.chartEndRestrictLinear a hQ)
  have loc : Loc (C ⊓ M) := fun _ =>
    nativeActualContractionEnd_localizes_on_overlap_cut j π b read e M d hM pre D (same ▸ point)
  have tgt : Loc (nativeActualCoverPair (nativeActualCutCover C U) p) :=
    (nativeActualCutCover_pair_eq_inter C U p).symm ▸ loc
  exact tgt (nativeActualCutCover_pair_into C U p)

#print axioms nativeActualContractionEnd_localizes_on_actual_cut_pair
end HigherReconstruction.D5ActualAffine
end
