import HigherReconstruction.HR67SameFNativeMarkedP1LeftOrigin
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The same marked left origin is excluded from the actual right
chart, by the original scheme pullback and the principal overlap.
Consequently its singleton is closed on the entire native marked
projective line, not just on the affine chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

theorem nativeSameFMarkedP1LeftOrigin_not_right :
    (nativeSameFMarkedP1LeftOriginMap K).base (IsLocalRing.closedPoint K) ∉
      Set.range (lineInclude K true).base := by
  let x₀ : lineAffine K := (nativeSameFMarkedP1LeftOriginAffineMap K).base (IsLocalRing.closedPoint K)
  let g := lineInclude K false
  let h := lineInclude K true
  letI : IsOpenImmersion h := lineInclude_isOpen K true
  let P := lineChart_pair K
  have hmark : (nativeSameFMarkedP1LeftOriginMap K).base (IsLocalRing.closedPoint K) =
      g.base x₀ := by
    rw [nativeSameFMarkedP1LeftOriginMap, Scheme.comp_base_apply]
  rw [hmark]
  intro hx
  change g.base x₀ ∈ Set.range h.base at hx
  have hd : x₀ ∈ Set.range (pullback.fst g h).base := by
    rw [IsOpenImmersion.range_pullback_fst_of_right h g]
    exact hx
  obtain ⟨t, ht⟩ := hd
  have hl : x₀ ∈ Set.range (lineLeft K).base := by
    refine ⟨P.isoPullback.inv.base t, ?_⟩
    rw [← Scheme.comp_base_apply, P.isoPullback_inv_fst]
    exact ht
  have hr : Set.range (lineLeft K).base =
      (PrimeSpectrum.basicOpen (lineX K) : Set (PrimeSpectrum (LineAffineRing K))) :=
    exactPrincipalSpec_range (lineX K)
  rw [hr] at hl
  exact (PrimeSpectrum.mem_basicOpen (lineX K) x₀).mp hl
    (nativeSameFMarkedP1LeftOriginAffine_lineX_mem K)

theorem nativeSameFMarkedP1LeftOrigin_isClosed :
    IsClosed ({(nativeSameFMarkedP1LeftOriginMap K).base (IsLocalRing.closedPoint K)} :
      Set (markedP1 K)) := by
  let x₀ : lineAffine K := (nativeSameFMarkedP1LeftOriginAffineMap K).base (IsLocalRing.closedPoint K)
  let y : markedP1 K := (nativeSameFMarkedP1LeftOriginMap K).base (IsLocalRing.closedPoint K)
  let g := lineInclude K false
  let h := lineInclude K true
  letI : IsOpenImmersion g := lineInclude_isOpen K false
  letI : IsOpenImmersion h := lineInclude_isOpen K true
  have hy : g.base x₀ = y := by
    change _ = (nativeSameFMarkedP1LeftOriginMap K).base (IsLocalRing.closedPoint K)
    rw [nativeSameFMarkedP1LeftOriginMap, Scheme.comp_base_apply]
  have h₀ : IsClosed ({x₀} : Set (lineAffine K)) := nativeSameFMarkedP1LeftOriginAffine_isClosed K
  have h₁ : y ∉ Set.range h.base := nativeSameFMarkedP1LeftOrigin_not_right K
  have he : ({y} : Set (markedP1 K))ᶜ = Set.range h.base ∪ g.base '' (({x₀} : Set (lineAffine K))ᶜ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, t, ht⟩ := lineChart_cover K z
      cases b
      · refine Or.inr ⟨t, ?_, ht⟩
        intro hh
        have ht₀ : t = x₀ := Set.mem_singleton_iff.mp hh
        exact hz (Set.mem_singleton_iff.mpr (ht.symm.trans ((congrArg g.base ht₀).trans hy)))
      · exact Or.inl ⟨t, ht⟩
    · intro hz hh
      have hzy : z = y := Set.mem_singleton_iff.mp hh
      rcases hz with hr | ⟨t, ht, hz⟩
      · exact h₁ (hzy ▸ hr)
      · have ht₀ : t = x₀ := g.isOpenEmbedding.injective (hz.trans (hzy.trans hy.symm))
        exact ht (Set.mem_singleton_iff.mpr ht₀)
  change IsClosed ({y} : Set (markedP1 K))
  apply isOpen_compl_iff.mp
  rw [he]
  exact h.isOpenEmbedding.isOpen_range.union (g.isOpenEmbedding.isOpenMap _ h₀.isOpen_compl)

#print axioms nativeSameFMarkedP1LeftOrigin_not_right
#print axioms nativeSameFMarkedP1LeftOrigin_isClosed
end HigherReconstruction.D5ActualAffine
end
