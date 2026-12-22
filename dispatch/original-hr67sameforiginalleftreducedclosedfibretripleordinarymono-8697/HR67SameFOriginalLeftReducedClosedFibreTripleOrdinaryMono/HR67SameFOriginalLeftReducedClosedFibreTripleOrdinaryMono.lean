import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTriple
import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairOrdinaryMono

/-! The actual original triple projection is a scheme monomorphism:
the two ordinary pair projections detect both reduced pair projections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_mono :
    Mono (nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c) := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let T := nativeSameFOriginalLeftReducedClosedFibreTriple f a b c
  let q := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c
  let u := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let v := nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c
  let q₀ := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  let q₁ := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a c
  let p₀ := pullback.fst (newPairLeft D a b) (newPairLeft D a c)
  let p₁ := pullback.snd (newPairLeft D a b) (newPairLeft D a c)
  letI : Mono q₀ := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_mono f a b
  letI : Mono q₁ := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_mono f a c
  have h₀ : q ≫ p₀ = u ≫ q₀ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_fst f a b c
  have h₁ : q ≫ p₁ = v ≫ q₁ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_snd f a b c
  change Mono q
  constructor
  intro Y m n h
  have step₀ (k : Y ⟶ T) : (k ≫ u) ≫ q₀ = (k ≫ q) ≫ p₀ := by
    calc
      _ = k ≫ (u ≫ q₀) := Category.assoc _ _ _
      _ = k ≫ (q ≫ p₀) := congrArg (fun g => k ≫ g) h₀.symm
      _ = _ := (Category.assoc _ _ _).symm
  have step₁ (k : Y ⟶ T) : (k ≫ v) ≫ q₁ = (k ≫ q) ≫ p₁ := by
    calc
      _ = k ≫ (v ≫ q₁) := Category.assoc _ _ _
      _ = k ≫ (q ≫ p₁) := congrArg (fun g => k ≫ g) h₁.symm
      _ = _ := (Category.assoc _ _ _).symm
  apply pullback.hom_ext
  · change m ≫ u = n ≫ u
    exact (cancel_mono q₀).mp ((step₀ m).trans ((congrArg (fun g => g ≫ p₀) h).trans (step₀ n).symm))
  · change m ≫ v = n ≫ v
    exact (cancel_mono q₁).mp ((step₁ m).trans ((congrArg (fun g => g ≫ p₁) h).trans (step₁ n).symm))

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_mono
end HigherReconstruction.D5ActualAffine
end
