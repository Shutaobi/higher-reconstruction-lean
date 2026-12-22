import HigherReconstruction.HR67SameFOriginalReducedClosedFibreTripleRotateOverGlued
import HigherReconstruction.HR67SameFOriginalClosedFibreTripleBaseChange

/-! Identify the actual t' used in the fixed three-face cocycle with
its two determinations on the same global reduction. Both tests
retain the original ordinary rotation and use the actual first or
second target-face presentation of the same base-change square.
No new correction replaces the one in the fixed GlueData. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalReducedClosedFibreGlueData_tripleCorrection_iff
    (w : nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      nativeSameFOriginalLeftReducedClosedFibreTriple f b c a) :
    let D := nativeSameFOriginalClosedFibreAtlasData f
    let G := nativeSameFOriginalReducedClosedFibreGlueData f
    let p := (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
        nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
    let p₁ := (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f b c) ≫
        nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
    let p₂ := (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f b a) ≫
        nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
    let q := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f b c a
    let old := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
      newTripleRotate D a b c
    (w = G.t' ⟨a⟩ ⟨b⟩ ⟨c⟩ ↔ w ≫ p₁ = p ∧ w ≫ q = old) ∧
      (w = G.t' ⟨a⟩ ⟨b⟩ ⟨c⟩ ↔ w ≫ p₂ = p ∧ w ≫ q = old) := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let p := (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
    nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
      nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  let p₁ := (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a ≫
    nativeSameFOriginalLeftReducedClosedFibrePair_left f b c) ≫
      nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
  let p₂ := (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a ≫
    nativeSameFOriginalLeftReducedClosedFibrePair_left f b a) ≫
      nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
  let q := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f b c a
  let old := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
    newTripleRotate D a b c
  let t := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let T₁ := nativeSameFOriginalLeftReducedClosedFibreTriple_baseChange f b c a
  let T₂ := nativeSameFOriginalLeftReducedClosedFibreTriple_baseChange_snd f b c a
  have h₁ : t ≫ p₁ = p := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_fst f a b c
  have h₂ : t ≫ p₂ = p := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_snd f a b c
  have hq : t ≫ q = old := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_toOrdinary f a b c
  change (w = t ↔ w ≫ p₁ = p ∧ w ≫ q = old) ∧
    (w = t ↔ w ≫ p₂ = p ∧ w ≫ q = old)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e
    exact ⟨(congrArg (fun k => k ≫ p₁) e).trans h₁, (congrArg (fun k => k ≫ q) e).trans hq⟩
  · rintro ⟨e, h⟩
    exact T₁.hom_ext (e.trans h₁.symm) (h.trans hq.symm)
  · intro e
    exact ⟨(congrArg (fun k => k ≫ p₂) e).trans h₂, (congrArg (fun k => k ≫ q) e).trans hq⟩
  · rintro ⟨e, h⟩
    exact T₂.hom_ext (e.trans h₂.symm) (h.trans hq.symm)

#print axioms nativeSameFOriginalReducedClosedFibreGlueData_tripleCorrection_iff
end HigherReconstruction.D5ActualAffine
end
